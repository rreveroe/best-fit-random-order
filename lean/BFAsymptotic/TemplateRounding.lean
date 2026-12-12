import BFAsymptotic.TemplateSlots
import BFAsymptotic.RankTemplate
import BFAsymptotic.WarmRankDeviation

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- The two physical roles are part of a type, even at equal sizes. -/
def largeFlag (J : Instance) (i : Label J) : Bool := decide (1/2 < J.size i)

private abbrev Role (J : Instance) (b : Bool) := {i : Label J // largeFlag J i = b}
private abbrev roleCount (J : Instance) (b : Bool) := Fintype.card (Role J b)

private theorem sorted_role (J : Instance) (b : Bool) : ∃ e : Fin (roleCount J b) ≃ Role J b,
    Antitone (fun i => J.size (e i).val) := by
  let f := (Fintype.equivFin (Role J b)).symm
  obtain ⟨p,hp⟩ := exists_rank_sort (roleCount J b) (fun i => -J.size (f i).val)
  refine ⟨p.trans f,fun i j hij => ?_⟩
  exact neg_le_neg_iff.mp (hp hij)

private def roleRanks (J : Instance) (b : Bool) : Fin (roleCount J b) ≃ Role J b := Classical.choose (sorted_role J b)

private theorem roleRanks_anti (J : Instance) (b : Bool) : Antitone (fun i => J.size (roleRanks J b i).val) :=
  Classical.choose_spec (sorted_role J b)

private def rankLabels (J : Instance) : (Σ b : Bool, Fin (roleCount J b)) ≃ Label J :=
  (Equiv.sigmaCongrRight (roleRanks J)).trans (Equiv.sigmaFiberEquiv (largeFlag J))

private theorem role_le (J : Instance) (b : Bool) : roleCount J b ≤ J.n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun x : Role J b => x.val) Subtype.val_injective

/-- Ceiling of N/g when N, g are positive, with a natural-number form
convenient for rank arithmetic. -/
def rankWidth (N g : ℕ) : ℕ := (N-1)/g+1

theorem rank_width_cover (N g : ℕ) (hN : 0 < N) (hg : 0 < g) : N ≤ g*rankWidth N g := by
  have hr := Nat.mod_lt (N-1) hg
  have hd := Nat.mod_add_div (N-1) g
  unfold rankWidth
  rw [Nat.mul_add,mul_one]
  omega

/-- Typed rounding and the exact injection into genuinely large-enough
slots of the original instance. -/
structure RoundedInventory (J : Instance) (g : ℕ) where
  kind : Label J → Bool × Fin g
  size : Bool × Fin g → ℝ
  size_pos : ∀ t, 0 < size t
  size_le_one : ∀ t, size t ≤ 1
  role_exact : ∀ i, countWeight (size (kind i)) = countWeight (J.size i)
  up : ∀ i, J.size i ≤ size (kind i)
  retained : Finset (Label J)
  shift : ↥retained ↪ Label J
  shift_size : ∀ i, size (kind i.val) ≤ J.size (shift i)
  shift_role : ∀ i, countWeight (size (kind i.val)) = countWeight (J.size (shift i))
  omitted : ((Finset.univ : Finset (Label J))\retained).card ≤ 2*(rankWidth J.n g-1)

def RoundedInventory.asInstance {J : Instance} {g : ℕ} (R : RoundedInventory J g) : Instance :=
  ⟨J.n,J.n_pos,R.size ∘ R.kind,fun i => R.size_pos (R.kind i),fun i => R.size_le_one (R.kind i)⟩

private theorem weight_eq_of_flag (a b : ℝ) (h : decide (1/2 < a) = decide (1/2 < b)) : countWeight a = countWeight b := by
  unfold countWeight
  have he : (1/2 < a) ↔ (1/2 < b) := by
    constructor <;> intro hh
    · exact of_decide_eq_true (h ▸ decide_eq_true hh)
    · exact of_decide_eq_true (h.symm ▸ decide_eq_true hh)
  by_cases ha : 1/2 < a
  · rw [if_pos ha,if_pos (he.mp ha)]
  · rw [if_neg ha,if_neg (fun hb => ha (he.mpr hb))]

set_option maxHeartbeats 900000 in
theorem rounded_inventory (J : Instance) (g : ℕ) (hg : 0 < g) : Nonempty (RoundedInventory J g) := by
  let q := rankWidth J.n g
  have hq : 0 < q := Nat.succ_pos _
  have hcover : J.n ≤ g*q := rank_width_cover J.n g J.n_pos hg
  let e := rankLabels J
  let x (b : Bool) (i : Nat) : ℝ :=
    if hi : i < roleCount J b then J.size (roleRanks J b ⟨i,hi⟩).val else 0
  have hx (b : Bool) : Antitone (x b) := by
    intro i j h
    by_cases hj : j < roleCount J b
    · dsimp only [x]
      rw [dif_pos (h.trans_lt hj),dif_pos hj]
      exact roleRanks_anti J b (show (⟨i,_⟩ : Fin (roleCount J b)) ≤ ⟨j,hj⟩ from h)
    · dsimp only [x]
      rw [dif_neg hj]
      split
      · exact (J.size_pos _).le
      · exact le_rfl
  have hrank (b : Bool) := rank_group_template (roleCount J b) q hq (x b) (hx b)
  let group (b : Bool) (i : Fin (roleCount J b)) : Fin g :=
    ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).2 (i.isLt.trans_le ((role_le J b).trans hcover))⟩
  let kind (i : Label J) : Bool × Fin g := ((e.symm i).1,group (e.symm i).1 (e.symm i).2)
  let y (t : Bool × Fin g) : ℝ :=
    if ht : t.2.val*q < roleCount J t.1 then J.size (roleRanks J t.1 ⟨t.2.val*q,ht⟩).val
    else if t.1 then 1 else 1/2
  have he (b : Bool) (i : Fin (roleCount J b)) : y (b,group b i) = x b ((i.val/q)*q) := by
    have hh := (Nat.div_mul_le_self i.val q).trans_lt i.isLt
    simp only [y,group,x,dif_pos hh]
  have hret (b : Bool) (i : Fin (roleCount J b)) : largeFlag J (e ⟨b,i⟩) = b := (roleRanks J b i).property
  have hroundFlag (b : Bool) (i : Fin (roleCount J b)) : decide (1/2 < y (b,group b i)) = b := by
    have hh := (Nat.div_mul_le_self i.val q).trans_lt i.isLt
    simp only [y,group,dif_pos hh]
    exact (roleRanks J b ⟨(i.val/q)*q,hh⟩).property
  let G := Finset.univ.filter (fun i : Label J => q-1 ≤ (e.symm i).2.val)
  let sh (i : ↥G) : Label J :=
    let j := e.symm i.val
    e ⟨j.1,⟨j.2.val-(q-1),(Nat.sub_le ..).trans_lt j.2.isLt⟩⟩
  have hsh : Function.Injective sh := by
    intro i j h
    have hh := e.injective h
    have hb' := congrArg (fun p : Σ b : Bool, Fin (roleCount J b) => p.1) hh
    have hb : (e.symm i.val).1 = (e.symm j.val).1 := hb'
    have hr : (e.symm i.val).2.val-(q-1) = (e.symm j.val).2.val-(q-1) := congrArg (fun p : Σ b : Bool, Fin (roleCount J b) => p.2.val) hh
    have hi := (Finset.mem_filter.mp i.property).2
    have hj := (Finset.mem_filter.mp j.property).2
    apply Subtype.ext
    apply e.symm.injective
    have hv : (e.symm i.val).2.val = (e.symm j.val).2.val := by omega
    generalize e.symm i.val = a at hb hv ⊢
    generalize e.symm j.val = c at hb hv ⊢
    obtain ⟨b,k⟩ := a
    obtain ⟨d,l⟩ := c
    change b = d at hb
    subst d
    exact congrArg (Sigma.mk b) (Fin.ext hv)
  refine ⟨⟨kind,y,?_,?_,?_,?_,G,⟨sh,hsh⟩,?_,?_,?_⟩⟩
  · intro t
    unfold y
    split
    · exact J.size_pos _
    · split <;> norm_num
  · intro t
    unfold y
    split
    · exact J.size_le_one _
    · split <;> norm_num
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective i
    unfold kind
    rw [e.symm_apply_apply]
    exact weight_eq_of_flag _ _ ((hroundFlag b j).trans (hret b j).symm)
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective i
    unfold kind
    rw [e.symm_apply_apply,he]
    have hh := (hrank b).1 j
    change x b j ≤ x b ((j.val/q)*q) at hh
    simpa only [x,dif_pos j.isLt] using hh
  · intro i
    let t := e.symm i.val
    let b := t.1
    let j := t.2
    have hj : q-1 ≤ j.val := (Finset.mem_filter.mp i.property).2
    obtain ⟨f,hf⟩ := (hrank b).2
    have hh := (hf ⟨j,hj⟩).2
    change x b ((j.val/q)*q) ≤ x b (f ⟨j,hj⟩).val at hh
    change y (b,group b j) ≤ J.size (e ⟨b,⟨j.val-(q-1),_⟩⟩)
    rw [he]
    have hc : f ⟨j,hj⟩ = ⟨j.val-(q-1),(Nat.sub_le ..).trans_lt j.isLt⟩ := Fin.ext (hf ⟨j,hj⟩).1
    rw [hc] at hh
    have hh' : x b (j.val-(q-1)) = J.size (e ⟨b,⟨j.val-(q-1),(Nat.sub_le ..).trans_lt j.isLt⟩⟩) := by
      dsimp only [x]
      rw [dif_pos ((Nat.sub_le j.val (q-1)).trans_lt j.isLt)]
      rfl
    change x b ((j.val/q)*q) ≤ x b (j.val-(q-1)) at hh
    rwa [hh'] at hh
  · intro i
    let t := e.symm i.val
    let b := t.1
    let j := t.2
    exact weight_eq_of_flag _ _ ((hroundFlag b j).trans (hret b ⟨j.val-(q-1),(Nat.sub_le ..).trans_lt j.isLt⟩).symm)
  · let F : ↥((Finset.univ : Finset (Label J))\G) → Bool × Fin (q-1) := fun i =>
      ⟨(e.symm i.val).1,⟨(e.symm i.val).2.val,Nat.lt_of_not_ge (fun h => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩⟩
    have hi : Function.Injective F := by
      intro i j hh
      have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg (fun p : Bool × Fin (q-1) => p.2.val) hh
      apply Subtype.ext
      apply e.symm.injective
      change (e.symm i.val).1 = (e.symm j.val).1 at h₁
      change (e.symm i.val).2.val = (e.symm j.val).2.val at h₂
      generalize e.symm i.val = a at h₁ h₂ ⊢
      generalize e.symm j.val = c at h₁ h₂ ⊢
      obtain ⟨b,k⟩ := a
      obtain ⟨d,l⟩ := c
      change b = d at h₁
      subst d
      exact congrArg (Sigma.mk b) (Fin.ext h₂)
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using Fintype.card_le_of_injective F hi

end
end BFAsymptotic
