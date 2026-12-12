import BFAsymptotic.WarmBlockWords

namespace BFAsymptotic.WarmSampling
open WarmClock
open scoped Classical

noncomputable section

/-- The disintegration key retains every large label and the positions
of all small labels, and no statistic of the resulting trajectory. -/
def blockMaskKey {B : Type*} {h : ℕ} (small : B → Prop) (w : Fin h → B) : Fin h → Option B :=
  fun j => if small (w j) then none else some (w j)

def smallSites {B : Type*} {h : ℕ} (small : B → Prop) (rep : Fin h → B) : Finset (Fin h) :=
  Finset.univ.filter (fun j => small (rep j))

def smallSitesEmb {B : Type*} {h : ℕ} (small : B → Prop) (rep : Fin h → B) :
    Fin (smallSites small rep).card ↪o Fin h := (smallSites small rep).orderEmbOfFin rfl

theorem mem_smallSitesEmb {B : Type*} {h : ℕ} (small : B → Prop) (rep : Fin h → B) (j : Fin h) :
    small (rep j) ↔ ∃ i, smallSitesEmb small rep i = j := by
  rw [← Set.mem_range,smallSitesEmb,Finset.range_orderEmbOfFin]
  simp [smallSites]

private theorem key_eq_small {B : Type*} {h : ℕ} (small : B → Prop) {w rep : Fin h → B}
    (he : blockMaskKey small w = blockMaskKey small rep) (j : Fin h) (hp : small (rep j)) : small (w j) := by
  have hj := congrFun he j
  by_contra hh
  simp [blockMaskKey,hp,hh] at hj

private theorem key_eq_large {B : Type*} {h : ℕ} (small : B → Prop) {w rep : Fin h → B}
    (he : blockMaskKey small w = blockMaskKey small rep) (j : Fin h) (hp : ¬ small (rep j)) : w j = rep j := by
  have hj := congrFun he j
  have hh : ¬ small (w j) := by
    intro hn
    simp [blockMaskKey,hp,hn] at hj
  simpa [blockMaskKey,hp,hh] using hj

/-- A fiber is exactly an independent small-label word under its uniform
law. The size of this alphabet need not be the same on different blocks. -/
def representativeMaskFiber {B : Type*} {h : ℕ} (small : B → Prop) (rep : Fin h → B) :
    {w : Fin h → B // blockMaskKey small w = blockMaskKey small rep} ≃
      (Fin (smallSites small rep).card → {x : B // small x}) where
  toFun w j := ⟨w.val (smallSitesEmb small rep j),key_eq_small small w.property _
    ((mem_smallSitesEmb small rep _).mpr ⟨j,rfl⟩)⟩
  invFun w := ⟨fillWord (smallSitesEmb small rep).toEmbedding rep (fun j => (w j).val),by
    funext j
    by_cases hp : small (rep j)
    · obtain ⟨i,rfl⟩ := (mem_smallSitesEmb small rep j).mp hp
      have hfill : fillWord (smallSitesEmb small rep).toEmbedding rep (fun j => (w j).val) (smallSitesEmb small rep i) = (w i).val := fillWord_at ..
      simp only [blockMaskKey,hfill,if_pos (w i).property,if_pos hp]
    · have hh : ¬ ∃ i, smallSitesEmb small rep i = j := fun he => hp ((mem_smallSitesEmb small rep j).mpr he)
      simp only [blockMaskKey,fillWord_else _ _ _ _ hh]⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    change fillWord (smallSitesEmb small rep).toEmbedding rep (fun i => w.val (smallSitesEmb small rep i)) j = w.val j
    by_cases hp : small (rep j)
    · obtain ⟨i,rfl⟩ := (mem_smallSitesEmb small rep j).mp hp
      exact fillWord_at (smallSitesEmb small rep).toEmbedding rep (fun i => w.val (smallSitesEmb small rep i)) i
    · have hh : ¬ ∃ i, smallSitesEmb small rep i = j := fun he => hp ((mem_smallSitesEmb small rep j).mpr he)
      rw [show fillWord (smallSitesEmb small rep).toEmbedding rep _ j = rep j from fillWord_else _ _ _ _ hh]
      exact (key_eq_large small w.property j hp).symm
  right_inv w := by
    funext j
    apply Subtype.ext
    exact fillWord_at (smallSitesEmb small rep).toEmbedding rep (fun i => (w i).val) j

/-- Average pointwise upper bounds on conditional means with their
actual fiber probabilities. Empty fibers contribute zero to both sums. -/
theorem mean_le_of_fiber_mean_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (key : X → Y) (f : X → ℝ) (d : ℝ)
    (hf : ∀ y, Nonempty {x // key x = y} → mean (fun x : {x // key x = y} => f x.val) ≤ d) :
    mean f ≤ d := by
  have hh (y : Y) : (∑ x with key x = y, f x) ≤ ((Finset.univ.filter (fun x => key x = y)).card:ℝ)*d := by
    let S := Finset.univ.filter (fun x => key x = y)
    by_cases H : S.Nonempty
    · obtain ⟨x,hx⟩ := H
      have he := hf y ⟨⟨x,(Finset.mem_filter.mp hx).2⟩⟩
      have hn : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      have hsum : (∑ t ∈ S,f t) = ∑ x : {x // key x = y}, f x.val := Finset.sum_subtype S (by simp [S]) f
      unfold mean at he
      rw [Fintype.card_subtype,← hsum] at he
      exact (by simpa only [mul_comm] using (div_le_iff₀ hn).mp he)
    · have hn : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp H
      change (∑ x ∈ S, f x) ≤ (S.card:ℝ)*d
      simp [hn]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hh y)
  rw [Finset.sum_fiberwise Finset.univ key f,← Finset.sum_mul,← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter] at hs
  simp at hs
  unfold mean
  apply (div_le_iff₀ (show 0 < (Fintype.card X:ℝ) by exact_mod_cast Fintype.card_pos (α := X))).2
  simpa only [mul_comm] using hs

end
end BFAsymptotic.WarmSampling
