import BFAbsolute.Rank78.Clock
import Mathlib.Data.Finset.Max

/-! Threshold stopping in increasing observation order, by counting entire reveal fibers. -/

namespace BFAbsolute.Rank78

noncomputable section

/-- The outcomes of a finite event, with no computability assumption on the event. -/
def finiteEvent {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : Finset Ω := by
  classical
  exact Finset.univ.filter E

@[simp] theorem mem_finiteEvent {Ω : Type*} [Fintype Ω] {E : Ω → Prop} {x : Ω} :
    x ∈ finiteEvent E ↔ E x := by
  classical
  simp [finiteEvent]

/-- The real-valued indicator used with `finiteMean`. -/
def finiteIndicator {Ω : Type*} (E : Ω → Prop) (x : Ω) : ℝ := by
  classical
  exact if E x then 1 else 0

@[simp] theorem finiteIndicator_of_pos {Ω : Type*} {E : Ω → Prop} {x : Ω} (h : E x) :
    finiteIndicator E x = 1 := by simp [finiteIndicator, h]

@[simp] theorem finiteIndicator_of_neg {Ω : Type*} {E : Ω → Prop} {x : Ω} (h : ¬ E x) :
    finiteIndicator E x = 0 := by simp [finiteIndicator, h]

/-- At cutoff `t` there is a hit, and no earlier cutoff in observation order hit. -/
def firstHitAt {Ω : Type*} {m : ℕ} (hit : Fin (m + 1) → Ω → Prop)
    (t : Fin (m + 1)) (x : Ω) : Prop :=
  hit t x ∧ ∀ s, s < t → ¬ hit s x

/-- First-hit outcomes form a partition: each outcome with any hit has exactly one part. -/
theorem existsUnique_firstHitAt {Ω : Type*} {m : ℕ} (hit : Fin (m + 1) → Ω → Prop)
    (x : Ω) (hx : ∃ t, hit t x) : ∃! t, firstHitAt hit t x := by
  classical
  let T := finiteEvent (fun t => hit t x)
  have hT : T.Nonempty := by
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, mem_finiteEvent.mpr ht⟩
  let t := T.min' hT
  have hmin (s : Fin (m + 1)) (hs : hit s x) : t ≤ s :=
    Finset.min'_le T s (mem_finiteEvent.mpr hs)
  have ht := (mem_finiteEvent (E := fun s : Fin (m+1) => hit s x)).mp (Finset.min'_mem T hT)
  refine ⟨t, ⟨ht, fun s hs hh => (not_lt_of_ge (hmin s hh)) hs⟩, ?_⟩
  intro s hs
  exact le_antisymm (le_of_not_gt (fun h => hs.2 t h ht)) (hmin s hs.1)

/-- The first-hit predicate at `t` depends only on the hits through `t`. -/
theorem firstHitAt_congr {Ω : Type*} {m : ℕ} {hit : Fin (m + 1) → Ω → Prop}
    {t : Fin (m + 1)} {x y : Ω} (h : ∀ s ≤ t, hit s x ↔ hit s y) :
    firstHitAt hit t x ↔ firstHitAt hit t y := by
  constructor
  · intro hx
    exact ⟨(h t le_rfl).mp hx.1, fun s hs hy => hx.2 s hs ((h s hs.le).mpr hy)⟩
  · intro hy
    exact ⟨(h t le_rfl).mpr hy.1, fun s hs hx => hy.2 s hs ((h s hs.le).mp hx)⟩

/-- Sum over the disjoint first-hit parts, equivalently over the event of ever hitting. -/
theorem sum_firstHit_parts {Ω : Type*} [Fintype Ω] {m : ℕ}
    (hit : Fin (m + 1) → Ω → Prop) (f : Ω → ℝ) :
    (∑ t, ∑ x ∈ finiteEvent (firstHitAt hit t), f x) =
      ∑ x ∈ finiteEvent (fun x => ∃ t, hit t x), f x := by
  classical
  simp only [finiteEvent, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∃ t, hit t x
  · obtain ⟨t, ht, huniq⟩ := existsUnique_firstHitAt hit x hx
    rw [if_pos hx, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · rw [if_pos ht]
    · intro s _ hst
      exact if_neg (show ¬ firstHitAt hit s x from fun hs => hst (huniq s hs))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro t _
    exact if_neg (show ¬ firstHitAt hit t x from fun ht => hx ⟨t, ht.1⟩)

/-- A full fiber of a statistic, as a finite set of outcomes. -/
def finiteFiber {Ω β : Type*} [Fintype Ω] (stat : Ω → β) (x : Ω) : Finset Ω :=
  finiteEvent (fun y => stat y = stat x)

@[simp] theorem mem_finiteFiber {Ω β : Type*} [Fintype Ω] {stat : Ω → β} {x y : Ω} :
    y ∈ finiteFiber stat x ↔ stat y = stat x := mem_finiteEvent

/-- Any event saturated under `stat` can be paid by a lower bound on the total
payoff of each of its full fibers. No sign restriction on the payoff is needed here. -/
theorem finiteEvent_paid_of_fibers {Ω β : Type*} [Fintype Ω]
    (stat : Ω → β) (E : Ω → Prop) (G : Ω → ℝ) (a : ℝ)
    (hsat : ∀ x y, stat y = stat x → E x → E y)
    (hpay : ∀ x, E x → a * ((finiteFiber stat x).card : ℝ) ≤
      ∑ y ∈ finiteFiber stat x, G y) :
    a * ((finiteEvent E).card : ℝ) ≤ ∑ y ∈ finiteEvent E, G y := by
  classical
  let S := finiteEvent E
  let T := S.image stat
  have hmaps (x : Ω) (hx : x ∈ S) : stat x ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  change a * (S.card : ℝ) ≤ ∑ y ∈ S, G y
  calc
    a * (S.card : ℝ) = ∑ y ∈ S, a := by
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ b ∈ T, ∑ y ∈ S with stat y = b, a :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => a)).symm
    _ ≤ ∑ b ∈ T, ∑ y ∈ S with stat y = b, G y := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have he : (S.filter fun y => stat y = stat x) = finiteFiber stat x := by
        ext y
        simp only [Finset.mem_filter, mem_finiteFiber]
        exact ⟨And.right, fun h => ⟨mem_finiteEvent.mpr (hsat x y h (mem_finiteEvent.mp hx)), h⟩⟩
      rw [he, Finset.sum_const, nsmul_eq_mul, mul_comm (↑(finiteFiber stat x).card : ℝ) a]
      exact hpay x (mem_finiteEvent.mp hx)
    _ = _ := Finset.sum_fiberwise_of_maps_to hmaps G

/-- Convert a conditional counting mean on a subtype fiber into its unnormalized bill. -/
theorem finiteFiber_paid_of_mean {Ω β : Type*} [Fintype Ω]
    (stat : Ω → β) (x : Ω) [Fintype {y : Ω // stat y = stat x}] (G : Ω → ℝ) (a : ℝ)
    (h : a ≤ finiteMean (fun y : {y : Ω // stat y = stat x} => G y.val)) :
    a * ((finiteFiber stat x).card : ℝ) ≤ ∑ y ∈ finiteFiber stat x, G y := by
  letI : Nonempty {y : Ω // stat y = stat x} := ⟨⟨x, rfl⟩⟩
  have hpos : (0 : ℝ) < Fintype.card {y : Ω // stat y = stat x} := by
    exact_mod_cast (Fintype.card_pos (α := {y : Ω // stat y = stat x}))
  have hsum (f : Ω → ℝ) : (∑ y ∈ finiteFiber stat x, f y) =
      ∑ y : {y : Ω // stat y = stat x}, f y.val :=
    Finset.sum_subtype (p := fun y => stat y = stat x) (finiteFiber stat x)
      (fun _ => mem_finiteFiber) f
  have hc := hsum (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hc
  unfold finiteMean at h
  rw [hsum G, hc]
  exact (le_div_iff₀ hpos).mp h

/-- A per-time bill on the first-hit parts suffices for the full threshold tail. -/
theorem finiteMean_firstHit_tail_of_parts {Ω : Type*} [Fintype Ω] {m : ℕ}
    (hit : Fin (m + 1) → Ω → Prop) (G : Ω → ℝ) (a : ℝ) (hG : ∀ x, 0 ≤ G x)
    (hpay : ∀ t, a * ((finiteEvent (firstHitAt hit t)).card : ℝ) ≤
      ∑ x ∈ finiteEvent (firstHitAt hit t), G x) :
    a * finiteMean (finiteIndicator (fun x => ∃ t, hit t x)) ≤ finiteMean G := by
  classical
  have hparts (t : Fin (m + 1)) :
      (∑ x ∈ finiteEvent (firstHitAt hit t), a) ≤ ∑ x ∈ finiteEvent (firstHitAt hit t), G x := by
    simpa [nsmul_eq_mul, mul_comm] using hpay t
  have hpaid := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hparts t)
  rw [sum_firstHit_parts hit (fun _ => a), sum_firstHit_parts hit G] at hpaid
  have hsubset : (∑ x ∈ finiteEvent (fun x => ∃ t, hit t x), G x) ≤ ∑ x, G x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hG x)
  have hcount : (∑ x, a * finiteIndicator (fun x => ∃ t, hit t x) x) =
      ∑ x ∈ finiteEvent (fun x => ∃ t, hit t x), a := by
    simp only [finiteEvent, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ∃ t, hit t x <;> simp [h]
  unfold finiteMean
  rw [← mul_div_assoc, Finset.mul_sum, hcount]
  exact div_le_div_of_nonneg_right (hpaid.trans hsubset) (Nat.cast_nonneg _)

/-- Finite threshold tail, with payoff certified on each hit fiber. The statistic at
cutoff `t` must determine all hits through `t`, not just the current hit. -/
theorem finiteMean_firstHit_tail {Ω : Type*} [Fintype Ω] {m : ℕ}
    {β : Fin (m + 1) → Type*} (stat : ∀ t, Ω → β t)
    (hit : Fin (m + 1) → Ω → Prop) (G : Ω → ℝ) (a : ℝ) (hG : ∀ x, 0 ≤ G x)
    (hobs : ∀ t x y, stat t y = stat t x → ∀ s ≤ t, hit s x ↔ hit s y)
    (hpay : ∀ t x, hit t x → a * ((finiteFiber (stat t) x).card : ℝ) ≤
      ∑ y ∈ finiteFiber (stat t) x, G y) :
    a * finiteMean (finiteIndicator (fun x => ∃ t, hit t x)) ≤ finiteMean G := by
  apply finiteMean_firstHit_tail_of_parts hit G a hG
  intro t
  exact finiteEvent_paid_of_fibers (stat t) (firstHitAt hit t) G a
    (fun x y h hx => (firstHitAt_congr (hobs t x y h)).mp hx)
    (fun x hx => hpay t x hx.1)

/-- A separate per-cutoff observability assumption suffices when the reveal fibers
refine in increasing observation order. -/
theorem finiteMean_firstHit_tail_of_refining {Ω : Type*} [Fintype Ω] {m : ℕ}
    {β : Fin (m + 1) → Type*} (stat : ∀ t, Ω → β t)
    (hit : Fin (m + 1) → Ω → Prop) (G : Ω → ℝ) (a : ℝ) (hG : ∀ x, 0 ≤ G x)
    (hrefine : ∀ s t, s ≤ t → ∀ x y, stat t y = stat t x → stat s y = stat s x)
    (hobs : ∀ t x y, stat t y = stat t x → (hit t x ↔ hit t y))
    (hpay : ∀ t x, hit t x → a * ((finiteFiber (stat t) x).card : ℝ) ≤
      ∑ y ∈ finiteFiber (stat t) x, G y) :
    a * finiteMean (finiteIndicator (fun x => ∃ t, hit t x)) ≤ finiteMean G :=
  finiteMean_firstHit_tail stat hit G a hG
    (fun t x y h s hs => hobs s x y (hrefine s t hs x y h)) hpay

end

end BFAbsolute.Rank78
