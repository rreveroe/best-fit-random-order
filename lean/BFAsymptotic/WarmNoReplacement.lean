import BFAsymptotic.ConditionalAverage
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BFAsymptotic.WarmSampling

noncomputable section
open scoped Classical

/-- Uniform finite average, also defined on an empty type. -/
def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ := (∑ x, f x) / (Fintype.card A : ℝ)

abbrev Good (r h : ℕ) := {w : Fin h → Fin r // Function.Injective w}
abbrev Bad (r h : ℕ) := {w : Fin h → Fin r // ¬ Function.Injective w}

private theorem collision_pair (r n : ℕ) (w : Bad r (n+1)) :
    ∃ p : Fin (n+1) × Fin (n+1), p.1 ≠ p.2 ∧ w.val p.1 = w.val p.2 := by
  by_contra! hn
  apply w.property
  intro i j hij
  by_contra hne
  exact hn (i,j) hne hij

/-- The ordered witness pair is allowed to depend on the entire bad word.
It is used only for an injection proving a union bound, not as a conditioning
variable. Deleting one of its coordinates loses no information. -/
theorem collision_card_le (r n : ℕ) : Fintype.card (Bad r (n+1)) ≤ (n+1)^2 * r^n := by
  let pair (w : Bad r (n+1)) := Classical.choose (collision_pair r n w)
  have prop (w : Bad r (n+1)) := Classical.choose_spec (collision_pair r n w)
  let v (w : Bad r (n+1)) : (Fin (n+1) × Fin (n+1)) × (Fin n → Fin r) :=
    (pair w,(pair w).2.removeNth w.val)
  have hv : Function.Injective v := by
    intro w z h
    have ha : pair w = pair z := congrArg Prod.fst h
    have hb : (pair w).2.removeNth w.val = (pair w).2.removeNth z.val := by
      rw [ha]
      simpa only [v,ha] using congrArg Prod.snd h
    have hw : (pair w).1 ≠ (pair w).2 ∧ w.val (pair w).1 = w.val (pair w).2 := prop w
    have hz : z.val (pair w).1 = z.val (pair w).2 := by rw [ha]; exact (prop z).2
    have other (j : Fin (n+1)) (hj : j ≠ (pair w).2) : w.val j = z.val j := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun hb k
    apply Subtype.ext
    funext j
    by_cases h : j = (pair w).2
    · rw [h,← hw.2,← hz]
      exact other _ hw.1
    · exact other _ h
  simpa [Fintype.card_fun, pow_two] using Fintype.card_le_of_injective v hv

/-- Conditioning a uniform sample on a nonempty event changes the expectation
of a statistic taking values in `[0,M]` by at most `M` times the excluded
mass. This is an identity and bound on finite sums, with no conditional
independence assertion. -/
theorem mean_restrict_error {A : Type*} [Fintype A] (G : A → Prop) [DecidablePred G]
    (hG : Nonempty {x // G x}) (f : A → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    |mean f - mean (fun x : {x // G x} => f x.val)| ≤
      M * ((Fintype.card {x // ¬ G x} : ℝ) / (Fintype.card A : ℝ)) := by
  let g : ℝ := Fintype.card {x // G x}
  let b : ℝ := Fintype.card {x // ¬G x}
  let a : ℝ := Fintype.card A
  let S : ℝ := ∑ x : {x // G x}, f x.val
  let T : ℝ := ∑ x : {x // ¬G x}, f x.val
  have hg : 0 < g := by dsimp [g]; exact_mod_cast Fintype.card_pos_iff.mpr hG
  have hb : 0 ≤ b := by positivity
  have ha : a = g+b := by
    have hn : Fintype.card {x // G x} ≤ Fintype.card A := Fintype.card_subtype_le G
    have he : Fintype.card A = Fintype.card {x // G x} + Fintype.card {x // ¬ G x} := by
      rw [Fintype.card_subtype_compl]
      omega
    dsimp [a,g,b]
    exact_mod_cast he
  have ha₀ : 0 < a := by linarith
  have hS : 0 ≤ S ∧ S ≤ g*M := by
    exact ⟨Finset.sum_nonneg (fun x _ => (hf x.val).1),
      by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun (x : {x // G x}) _ => (hf x.val).2))⟩
  have hT : 0 ≤ T ∧ T ≤ b*M := by
    exact ⟨Finset.sum_nonneg (fun x _ => (hf x.val).1),
      by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun (x : {x // ¬G x}) _ => (hf x.val).2))⟩
  have hm : 0 ≤ S/g ∧ S/g ≤ M :=
    ⟨div_nonneg hS.1 hg.le,(div_le_iff₀ hg).mpr (by simpa [mul_comm] using hS.2)⟩
  have hfiber : (∑ x, f x) = S+T := (Fintype.sum_subtype_add_sum_subtype G f).symm
  have he : (S+T)/a-S/g = (T-b*(S/g))/a := by
    field_simp [ha₀.ne',hg.ne']
    rw [ha]
    ring
  unfold mean
  rw [hfiber]
  change |(S+T)/a-S/g| ≤ M*(b/a)
  rw [he, abs_div, abs_of_pos ha₀, ← mul_div_assoc M b a]
  apply (div_le_div_iff_of_pos_right ha₀).2
  apply abs_le.mpr
  have hbS₁ : 0 ≤ b*(S/g) := mul_nonneg hb hm.1
  have hbS₂ : b*(S/g) ≤ b*M := mul_le_mul_of_nonneg_left hm.2 hb
  constructor <;> linarith only [hT.1,hT.2,hbS₁,hbS₂,mul_comm M b]

private theorem good_nonempty (r h : ℕ) (hh : h ≤ r) : Nonempty (Good r h) :=
  ⟨⟨Fin.castLE hh, fun _ _ he => Fin.ext (congrArg (fun z : Fin r => z.val) he)⟩⟩

/-- With-replacement sampling differs from uniform sampling of distinct
ordered labels by at most `M * h²/r`, for a statistic in `[0,M]`.
The correction depends on labels, not on sizes, state, or old boxes. -/
theorem block_mean_error (r h : ℕ) (hr : 0 < r) (hh : h ≤ r)
    (f : (Fin h → Fin r) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    |mean f - mean (fun x : Good r h => f x.val)| ≤ M*((h:ℝ)^2/(r:ℝ)) := by
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have he := mean_restrict_error (fun w : Fin h → Fin r => Function.Injective w)
    (good_nonempty r h hh) f M hM hf
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hM)
  change (Fintype.card (Bad r h) : ℝ) / (Fintype.card (Fin h → Fin r) : ℝ) ≤ (h:ℝ)^2/(r:ℝ)
  cases h with
  | zero =>
    haveI : IsEmpty (Bad r 0) := ⟨fun w => w.property (fun i => i.elim0)⟩
    simp
  | succ n =>
    have hc : (Fintype.card (Bad r (n+1)):ℝ) ≤ ((n:ℝ)+1)^2*(r:ℝ)^n := by
      exact_mod_cast collision_card_le r n
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, Nat.cast_pow, pow_succ, Nat.cast_succ]
    apply (div_le_iff₀ (mul_pos (pow_pos hr₀ _) hr₀)).2
    rw [mul_comm ((r:ℝ)^n), ← mul_assoc, div_mul_cancel₀ _ hr₀.ne']
    exact hc

/-- The first h positions of a uniform permutation, with tags distinct. -/
def prefixWord (r h : ℕ) (hh : h ≤ r) (π : Equiv.Perm (Fin r)) : Good r h :=
  ⟨fun j => π (j.castLE hh), π.injective.comp (fun _ _ he => Fin.ext (congrArg (fun z : Fin r => z.val) he))⟩

private theorem prefix_surjective (r h : ℕ) (hh : h ≤ r) : Function.Surjective (prefixWord r h hh) := by
  intro w
  let e₀ : Fin h ↪ Fin r := ⟨Fin.castLE hh,fun _ _ he => Fin.ext (congrArg (fun z : Fin r => z.val) he)⟩
  let e₁ : Fin h ↪ Fin r := ⟨w.val,w.property⟩
  let e := e₀.toEquivRange.symm.trans e₁.toEquivRange
  refine ⟨e.extendSubtype,Subtype.ext (funext (fun j => ?_))⟩
  change e.extendSubtype (e₀ j) = e₁ j
  have hrange : e₀ j ∈ Set.range e₀ := ⟨j,rfl⟩
  rw [e.extendSubtype_apply_of_mem _ hrange]
  exact congrArg Subtype.val (by simp [e,Function.Embedding.toEquivRange] :
    e (e₀.toEquivRange j) = e₁.toEquivRange j)

private theorem prefix_fiber_card_eq (r h : ℕ) (hh : h ≤ r) (w z : Good r h) :
    Fintype.card {π // prefixWord r h hh π = w} = Fintype.card {π // prefixWord r h hh π = z} := by
  obtain ⟨p,hp⟩ := prefix_surjective r h hh w
  obtain ⟨q,hq⟩ := prefix_surjective r h hh z
  let a := p.symm.trans q
  have ha (j : Fin h) : a (w.val j) = z.val j := by
    rw [← hp, ← hq]
    change q (p.symm (p (j.castLE hh))) = q (j.castLE hh)
    rw [p.symm_apply_apply]
  apply Fintype.card_congr
  exact {
    toFun := fun π => ⟨π.val.trans a, Subtype.ext (funext (fun j => by
      change a (π.val (j.castLE hh)) = z.val j
      rw [show π.val (j.castLE hh) = w.val j from congrFun (congrArg Subtype.val π.property) j,ha]) )⟩
    invFun := fun π => ⟨π.val.trans a.symm, Subtype.ext (funext (fun j => by
      change a.symm (π.val (j.castLE hh)) = w.val j
      rw [show π.val (j.castLE hh) = z.val j from congrFun (congrArg Subtype.val π.property) j,
        ← ha, a.symm_apply_apply]))⟩
    left_inv := fun π => Subtype.ext (Equiv.ext (fun j => a.symm_apply_apply (π.val j)))
    right_inv := fun π => Subtype.ext (Equiv.ext (fun j => a.apply_symm_apply (π.val j))) }

/-- Prefix law before any statistic of the block (such as success or an
opening) is inspected. In particular, repeated sizes do not merge labels. -/
theorem mean_perm_prefix (r h : ℕ) (hh : h ≤ r) (f : (Fin h → Fin r) → ℝ) :
    mean (fun π => f (prefixWord r h hh π).val) = mean (fun w : Good r h => f w.val) := by
  let p := prefixWord r h hh
  let z := p (Equiv.refl _)
  let c := Fintype.card {π // p π = z}
  have hc : 0 < c := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,rfl⟩⟩
  exact uniform_mean_of_constant_fibers p c hc (fun w => prefix_fiber_card_eq r h hh w z) (fun w => f w.val)

/-- The actual finite-permutation block estimate, for a freshly fixed
label set. It is not conditioned on a subsequently chosen block outcome. -/
theorem mean_perm_prefix_error (r h : ℕ) (hr : 0 < r) (hh : h ≤ r)
    (f : (Fin h → Fin r) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    |mean f - mean (fun π => f (prefixWord r h hh π).val)| ≤ M*((h:ℝ)^2/(r:ℝ)) := by
  rw [mean_perm_prefix]
  exact block_mean_error r h hr hh f M hM hf

end
end BFAsymptotic.WarmSampling
