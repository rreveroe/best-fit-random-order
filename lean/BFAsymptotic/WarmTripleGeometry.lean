import BFAsymptotic.WarmCalendarError
import Mathlib.Tactic.FinCases

namespace BFAsymptotic.WarmTrials

/-- Sorted sizes of one actually feasible pure-small triple. -/
structure Triple where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  order₁ : lo ≤ mid
  order₂ : mid ≤ hi
  capacity : lo+mid+hi ≤ 1

noncomputable section
open scoped Classical

def Triple.repaired (t : Triple) (z : ℝ) : Fin 3 → ℝ :=
  ![t.lo,t.mid,if 1-z < t.mid+t.hi then t.lo else t.hi]

def Triple.maxPos (t : Triple) (z : ℝ) : Fin 3 := if 1-z < t.mid+t.hi then 1 else 2

/-- Repair changes at most the largest original item; the associated
original low item is strictly below the threshold. -/
theorem Triple.changed_has_low (t : Triple) (z : ℝ) (h : 1-z < t.mid+t.hi) : t.lo < z := by
  linarith only [t.capacity,h]

/-- On repair, the sum of the greatest and any other entry is at most
`1-z`, including ties at the greatest value. -/
theorem Triple.repaired_spec (t : Triple) (z : ℝ) (hz : z ≤ 1/3) :
    let a := t.repaired z
    let i := t.maxPos z
    (∀ j, a j ≤ a i) ∧ (∀ j, j ≠ i → a j + a i ≤ 1-z) := by
  have hlo : t.lo+t.mid ≤ 1-z := by linarith only [t.order₁,t.order₂,t.capacity,hz]
  dsimp only
  by_cases hbad : 1-z < t.mid+t.hi
  · simp only [Triple.repaired,Triple.maxPos,if_pos hbad]
    constructor
    · intro j; fin_cases j <;> simp [t.order₁]
    · intro j hj
      fin_cases j
      · exact hlo
      · exact (hj rfl).elim
      · exact hlo
  · simp only [Triple.repaired,Triple.maxPos,if_neg hbad]
    have hb := not_lt.mp hbad
    constructor
    · intro j; fin_cases j <;> simp [t.order₂,t.order₁.trans t.order₂]
    · intro j hj
      fin_cases j
      · change t.lo+t.hi ≤ 1-z
        linarith only [t.order₁,hb]
      · exact hb
      · exact (hj rfl).elim

/-- Given any two repaired triples (possibly equal), there are at least
six ordered compatible cross pair choices out of the nine. -/
theorem repaired_cross_six (a b : Triple) (z : ℝ) (hz : z ≤ 1/3) :
    6 ≤ ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => a.repaired z p.1 + b.repaired z p.2 ≤ 1-z)).card := by
  obtain ⟨ha,ha'⟩ := a.repaired_spec z hz
  obtain ⟨hb,hb'⟩ := b.repaired_spec z hz
  have htwo (i : Fin 3) : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  rcases le_total (b.repaired z (b.maxPos z)) (a.repaired z (a.maxPos z)) with h | h
  · let good := ((Finset.univ : Finset (Fin 3)).erase (a.maxPos z)) ×ˢ (Finset.univ : Finset (Fin 3))
    have hc : good.card = 6 := by simp [good,Finset.card_product,htwo]
    rw [← hc]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp₁,_⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (add_le_add_left ((hb p.2).trans h) _).trans (ha' p.1 (Finset.mem_erase.mp hp₁).1)⟩
  · let good := (Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset (Fin 3)).erase (b.maxPos z))
    have hc : good.card = 6 := by simp [good,Finset.card_product,htwo]
    rw [← hc]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨_,hp₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((add_le_add_right ((ha p.1).trans h) _).trans (by simpa [add_comm] using hb' p.2 (Finset.mem_erase.mp hp₂).1))⟩

end
end BFAsymptotic.WarmTrials
