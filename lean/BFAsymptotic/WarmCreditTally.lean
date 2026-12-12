import BFAsymptotic.WarmEpochCharge

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag
open scoped Classical

variable {A : Type*}

/-- The actual destination is a new singleton still waiting for a seed.
The observation is from the pre-arrival frame. -/
def HitsSeed (I : Input A) (t : Clock I) : Prop :=
  ∃ j z, I.dest t = some j ∧ (I.frame t.val)[j]? = some z ∧ SingleSeed z

theorem cancellation_iff_hits_seed (I : Input A) (hl : I.Legal) (t : Clock I) :
    (∃ f, Cancelled I f t) ↔ HitsSeed I t ∧ ¬ smallVisit I t := by
  constructor
  · rintro ⟨f,⟨a,ha⟩,hn,hs⟩
    have hd : I.dest f = some (I.frame f.val).length := by simp [Input.dest,ha.1.1,land,ha.2]
    have hq (u : ℕ) (hu₁ : f.val < u) (hu₂ : u < t.val) : I.dest u ≠ I.dest f :=
      hn.2.2 ⟨u,hu₂.trans t.isLt⟩ hu₁ hu₂
    have hz := seed_waiting_record ha t.val hn.1 hq
    exact ⟨⟨_,_,hn.2.1.trans hd,hz,⟨rfl,rfl⟩⟩,hs⟩
  · rintro ⟨⟨j,z,hj,hz,hs⟩,hsmall⟩
    obtain ⟨f,a,hft,ha,hj',_,hq⟩ := seed_origin I hl t.val j t.isLt.le z hz hs
    have hd : I.dest f = some j := by simp [Input.dest,ha.1.1,land,ha.2,hj']
    exact ⟨f,⟨a,ha⟩,⟨hft,hj.trans hd.symm,fun u hu₁ hu₂ => by rw [hd]; exact hq u.val hu₁ hu₂⟩,hsmall⟩

private theorem other_iff (I : Input A) (t : Clock I) :
    OtherSmall I t ↔ smallVisit I t ∧ I.dest t ≠ some (I.frame t.val).length ∧ ¬ HitsSeed I t := by
  have hseed (ha : smallVisit I t) : SeedEvent I t ↔ I.dest t = some (I.frame t.val).length ∨ HitsSeed I t := by
    constructor
    · rintro (⟨a,h⟩ | ⟨a,j,z,hs,hj,hz,hseed⟩)
      · exact Or.inl (by simp [Input.dest,h.1.1,land,h.2])
      · exact Or.inr ⟨j,z,hj,hz,hseed⟩
    · obtain ⟨a,ha⟩ := ha
      rintro (hn | ⟨j,z,hj,hz,hs⟩)
      · left
        refine ⟨a,ha,?_⟩
        cases ht : target (loads (I.frame t.val)) (I.size a) with
        | none => rfl
        | some i =>
          have hi : i.val < (I.frame t.val).length := by simpa [loads] using i.isLt
          simp only [Input.dest,ha.1,land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hn
          omega
      · exact Or.inr ⟨a,j,z,ha,hj,hz,hs⟩
  constructor
  · rintro ⟨ha,hn⟩; exact ⟨ha,fun h => hn ((hseed ha).mpr (Or.inl h)),fun h => hn ((hseed ha).mpr (Or.inr h))⟩
  · rintro ⟨ha,hn,hj⟩; exact ⟨ha,fun h => ((hseed ha).mp h).elim hn hj⟩

private def Wbox (b : Box) : ℕ := (warmBinTotals b.log).other
private def Rbox (b : Box) : ℕ := (warmBinTotals b.log).stopped

private theorem put_credits (b : Box) (r : WarmTag) (x : ℝ) (hv : Valid b) :
    Wbox (put b r x) = Wbox b + (if r = S ∧ ¬ SingleSeed b then 1 else 0) ∧
    Rbox (put b r x) = Rbox b + (if r ≠ S ∧ SingleSeed b then 1 else 0) := by
  rcases b with ⟨y,o,ls⟩
  cases o with
  | true => cases r <;> simp [put,Wbox,Rbox,warmBinTotals,SingleSeed,List.count_append]
  | false =>
    have hne : ls ≠ [] := hv.2.2.2.2 rfl
    cases ls with
    | nil => exact (hne rfl).elim
    | cons a as =>
      cases a <;> cases as with
      | nil => cases r <;> simp [put,Wbox,Rbox,warmBinTotals,SingleSeed]
      | cons b bs =>
        cases b <;> cases r <;> simp [put,Wbox,Rbox,warmBinTotals,SingleSeed,List.count_append]

private theorem tally_eq_book (s : Table) :
    tally Wbox s = (warmTotals (book s)).other ∧ tally Rbox s = (warmTotals (book s)).stopped := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    simp only [tally,book,List.map_cons,List.sum_cons,warmTotals,List.foldr_cons,WarmTotals.plus] at *
    exact ⟨congrArg (fun v => Wbox a+v) ih.1,congrArg (fun v => Rbox a+v) ih.2⟩

private theorem hits_seed_at {I : Input A} {t : Clock I} {j : ℕ} (hd : I.dest t = some j) :
    HitsSeed I t ↔ ∃ z, (I.frame t.val)[j]? = some z ∧ SingleSeed z := by
  constructor
  · rintro ⟨i,z,hi,hz,hs⟩
    have he := Option.some.inj (hi.symm.trans hd)
    subst i
    exact ⟨z,hz,hs⟩
  · rintro ⟨z,hz,hs⟩
    exact ⟨j,z,hd,hz,hs⟩

private theorem hits_existing_seed {I : Input A} {t : Clock I} (j : Fin (I.frame t.val).length)
    (hd : I.dest t = some j.val) : HitsSeed I t ↔ SingleSeed ((I.frame t.val).get j) := by
  rw [hits_seed_at hd]
  simp [j.isLt]

private theorem hits_new_not_seed {I : Input A} {t : Clock I} (hd : I.dest t = some (I.frame t.val).length) :
    ¬ HitsSeed I t := by simp [hits_seed_at hd]

private theorem growth_credits (I : Input A) (hl : I.Legal) (t : Clock I) :
    tally Wbox (I.frame (t.val+1)) = tally Wbox (I.frame t.val)+(if OtherSmall I t then 1 else 0) ∧
    tally Rbox (I.frame (t.val+1)) = tally Rbox (I.frame t.val)+(if ∃ f, Cancelled I f t then 1 else 0) := by
  let s := I.frame t.val
  have hs : Legal s := I.frame_legal hl t.val t.isLt.le
  have hact := hl.2 t.val t.isLt
  rw [Input.frame]
  rw [if_congr (other_iff I t) rfl rfl,if_congr (cancellation_iff_hits_seed I hl t) rfl rfl]
  cases he : I.action t with
  | regular a =>
    have hsmall : smallVisit I t ↔ I.size a ≤ 1/2 := by simp [smallVisit,SmallAt,he]
    cases ht : target (loads s) (I.size a) with
    | none =>
      have hd : I.dest t = some s.length := by simp [Input.dest,he,land,s,ht]
      have hn := hits_new_not_seed hd
      cases hr : role (I.size a) <;>
        simp [replay,s,ht,hd,hn,tally_open,Wbox,Rbox,warmBinTotals,hr]
    | some i =>
      let j : Fin s.length := ⟨i.val,by simpa [loads] using i.isLt⟩
      have hd : I.dest t = some j.val := by simp [Input.dest,he,land,s,ht,j]
      have hseed := hits_existing_seed (I:=I) (t:=t) j hd
      have hne : j.val ≠ s.length := ne_of_lt j.isLt
      have hpc := put_credits (s.get j) (role (I.size a)) (I.size a) (hs j)
      have hW := tally_fill Wbox s j _ _ _ hpc.1
      have hR := tally_fill Rbox s j _ _ _ hpc.2
      have hrep : replay I.size s (.regular a) = fill s j (role (I.size a)) (I.size a) := by simp only [replay,ht]; rfl
      rw [hrep,hW,hR]
      have hne' : j.val ≠ (I.frame t.val).length := hne
      change HitsSeed I t ↔ SingleSeed (s.get j) at hseed
      by_cases hx : smallVisit I t
      · have hrole : role (I.size a) = S := if_neg (not_lt_of_ge (hsmall.mp hx))
        simp [hrole,hx,hseed,hd,hne',s]
      · have hrole : role (I.size a) = L := if_pos (lt_of_not_ge (fun h => hx (hsmall.mpr h)))
        simp [hrole,hx,hseed,s]
  | extraOpen x =>
    have hd : I.dest t = some s.length := by simp [Input.dest,he,land,s]
    have hn := hits_new_not_seed hd
    simp [replay,s,hd,hn,tally_open,Wbox,Rbox,warmBinTotals]
  | extraFill i x =>
    rw [he] at hact
    obtain ⟨hi,_,_⟩ := hact
    let j : Fin s.length := ⟨i,hi⟩
    have hd : I.dest t = some j.val := by simp [Input.dest,he,land,j]
    have hseed := hits_existing_seed (I:=I) (t:=t) j hd
    have hsmall : ¬ smallVisit I t := by simp [smallVisit,SmallAt,he]
    have hpc := put_credits (s.get j) E x (hs j)
    have hW := tally_fill Wbox s j _ _ _ hpc.1
    have hR := tally_fill Rbox s j _ _ _ hpc.2
    have hi' : i < s.length := hi
    have hrep : replay I.size s (.extraFill i x) = fill s j E x := by rw [replay,dif_pos hi']
    rw [hrep]
    change HitsSeed I t ↔ SingleSeed (s.get j) at hseed
    simp [hW,hR,hsmall,hseed,s]
  | skip =>
    have hsmall : ¬ smallVisit I t := by simp [smallVisit,SmallAt,he]
    have hd : I.dest t = none := by simp [Input.dest,he,land]
    have hn : ¬ HitsSeed I t := by simp [HitsSeed,hd]
    simp [replay,hsmall,hn]

noncomputable def countUntil (I : Input A) (P : Clock I → Prop) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Clock I)).filter (fun t => t.val < n ∧ P t)).card

theorem countUntil_succ (I : Input A) (P : Clock I → Prop) (t : Clock I) :
    countUntil I P (t.val+1) = countUntil I P t.val+(if P t then 1 else 0) := by
  let s := (Finset.univ : Finset (Clock I)).filter (fun u => u.val < t.val ∧ P u)
  have hnot : t ∉ s := by simp [s]
  by_cases h : P t
  · have he : (Finset.univ.filter fun u : Clock I => u.val < t.val+1 ∧ P u) = insert t s := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,s]
      constructor
      · rintro ⟨hu,hp⟩
        by_cases hv : u.val < t.val
        · exact Or.inr ⟨hv,hp⟩
        · exact Or.inl (Fin.ext (by omega))
      · rintro (rfl | ⟨hu,hp⟩)
        · exact ⟨Nat.lt_succ_self _,h⟩
        · exact ⟨by omega,hp⟩
    rw [countUntil,he,Finset.card_insert_of_notMem hnot,if_pos h]
    rfl
  · have he : (Finset.univ.filter fun u : Clock I => u.val < t.val+1 ∧ P u) = s := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,s]
      constructor
      · rintro ⟨hu,hp⟩
        by_cases hv : u.val < t.val
        · exact ⟨hv,hp⟩
        · have hz : u = t := Fin.ext (by omega)
          exact (h (hz ▸ hp)).elim
      · rintro ⟨hu,hp⟩
        exact ⟨by omega,hp⟩
    rw [countUntil,he,if_neg h,Nat.add_zero]
    rfl

/-- The chronological W and R tokens are the actual book counts, not
extra charges imposed on old boxes or on unused padding. -/
theorem credit_tallies (I : Input A) (hl : I.Legal) (n : ℕ) (hn : n ≤ I.n) :
    (warmTotals (book (I.frame n))).other = countUntil I (OtherSmall I) n ∧
    (warmTotals (book (I.frame n))).stopped = countUntil I (fun u => ∃ f, Cancelled I f u) n := by
  rw [← (tally_eq_book _).1,← (tally_eq_book _).2]
  induction n with
  | zero =>
    have h₀ : tally Wbox (beginWith I.initial) = 0 ∧ tally Rbox (beginWith I.initial) = 0 := by
      generalize I.initial = s
      induction s with
      | nil => exact ⟨rfl,rfl⟩
      | cons a as ih =>
        change tally Wbox (⟨a,true,[]⟩ :: beginWith as) = 0 ∧ tally Rbox (⟨a,true,[]⟩ :: beginWith as) = 0
        simp only [tally,List.map_cons,List.sum_cons,Wbox,Rbox,warmBinTotals] at *
        simpa using ih
    simpa [Input.frame,countUntil] using h₀
  | succ n ih =>
    let t : Clock I := ⟨n,by omega⟩
    obtain ⟨hw,hr⟩ := growth_credits I hl t
    have h₁ := countUntil_succ I (OtherSmall I) t
    have h₂ := countUntil_succ I (fun u => ∃ f, Cancelled I f u) t
    have hW := (ih (by omega)).1
    have hR := (ih (by omega)).2
    have ht : t.val = n := rfl
    simp only [ht] at hw hr h₁ h₂
    refine ⟨hw.trans (by rw [hW,h₁]),hr.trans ?_⟩
    rw [hR,h₂]
    by_cases h : ∃ f, Cancelled I f t <;> simp [h]

private theorem interval_card_sum {Γ : Type*} [Fintype Γ]
    (I : Input A) (P : Clock I → Prop) (start stop : Γ → ℕ)
    (hsep : ∀ j k, j ≠ k → stop j ≤ start k ∨ stop k ≤ start j) :
    (∑ j, Fintype.card {u : Clock I // start j ≤ u.val ∧ u.val < stop j ∧ P u}) ≤ countUntil I P I.n := by
  let f (x : Σ j, {u : Clock I // start j ≤ u.val ∧ u.val < stop j ∧ P u}) : {u : Clock I // P u} :=
    ⟨x.2.val,x.2.property.2.2⟩
  have hi : Function.Injective f := by
    rintro ⟨j,a⟩ ⟨k,b⟩ he
    have hab : a.val = b.val := congrArg Subtype.val he
    have heq : j = k := by
      by_contra! hne
      have ha₁ := a.property.1
      have ha₂ := a.property.2.1
      have hb₁ := b.property.1
      have hb₂ := b.property.2.1
      rw [hab] at ha₁ ha₂
      rcases hsep j k hne with h | h <;> omega
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext hab)
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_sigma] at h
  convert h using 1
  rw [countUntil,Fintype.card_subtype]
  apply congrArg Finset.card
  ext u
  simp

/-- On the fixed disjoint blocks, pollution can pay each W and R visit
only once. The total error from singletons crossing block starts is at
most one per block, including the boundary of an unfinished final block. -/
theorem calendar_contamination_book {Γ : Type*} [Fintype Γ] (I : Input A) (hl : I.Legal)
    (start stop : Γ → ℕ) (hsep : ∀ j k, j ≠ k → stop j ≤ start k ∨ stop k ≤ start j) :
    let a := warmTotals (book (I.frame I.n))
    (∑ j, Fintype.card (BadCompletion I (start j) (stop j))) ≤ a.other+a.stopped+Fintype.card Γ := by
  have hW := interval_card_sum I (OtherSmall I) start stop hsep
  have hR := interval_card_sum I (fun u => ∃ f, Cancelled I f u) start stop hsep
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Γ) _ => contamination_card I hl (start j) (stop j))
  have hconst : (∑ _ : Γ, (1:ℕ)) = Fintype.card Γ := by simp
  simp only [Finset.sum_add_distrib,hconst] at hsum
  obtain ⟨hw,hr⟩ := credit_tallies I hl I.n le_rfl
  change (∑ j, Fintype.card (WCredit I (start j) (stop j))) ≤ countUntil I (OtherSmall I) I.n at hW
  have hR' : (∑ j, Fintype.card (RCredit I (start j) (stop j))) ≤ countUntil I (fun u => ∃ f, Cancelled I f u) I.n := by
    refine le_trans (le_of_eq ?_) hR
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (@Fintype.card (RCredit I (start j) (stop j))) (Subsingleton.elim _ _)
  dsimp only
  omega

end BFAsymptotic.WarmClock
