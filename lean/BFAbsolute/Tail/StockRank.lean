import BFShared
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin

namespace BFAbsolute.Tail

noncomputable section

/-- Increasing size rank, with ties resolved by the original finite index. -/
structure Ranked (α : Type*) [Fintype α] (value : α → ℝ) where
  enumeration : Fin (Fintype.card α) ≃ α
  ordered : Monotone (value ∘ enumeration)

def sizeRank (α : Type*) [LinearOrder α] [Fintype α] (value : α → ℝ) : Ranked α value := by
  let key : α ↪ Lex (ℝ × α) :=
    ⟨fun i => toLex (value i, i), fun _ _ h => congrArg (fun a => (ofLex a).2) h⟩
  let S := (Finset.univ : Finset α).map key
  have hS : S.card = Fintype.card α := by simp [S]
  let E : α ≃ ↥S := Equiv.ofBijective (fun i => ⟨key i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h => key.injective (congrArg Subtype.val h), fun a => by
      obtain ⟨i, _, h⟩ := Finset.mem_map.mp a.property
      exact ⟨i, Subtype.ext h⟩⟩
  let r := S.orderIsoOfFin hS
  refine ⟨r.toEquiv.trans E.symm, ?_⟩
  intro i j hij
  have he (i : Fin (Fintype.card α)) : key (E.symm (r i)) = (r i).val :=
    congrArg Subtype.val (E.apply_symm_apply (r i))
  have hle : key (E.symm (r i)) ≤ key (E.symm (r j)) := by
    rw [he, he]
    exact r.monotone hij
  exact (Prod.Lex.toLex_le_toLex'.mp hle).1

/-- The two sides count the pivot rank on both sides. Empty populations have
no pivot label and keep their supplied default size. -/
structure RankCut (α : Type*) [Fintype α] (value : α → ℝ) (r : ℕ) (fallback : ℝ) where
  threshold : ℝ
  low : Finset α
  high : Finset α
  low_count : low.card = r
  high_count : 0 < Fintype.card α → high.card = Fintype.card α + 1 - r
  low_bound : ∀ i ∈ low, value i ≤ threshold
  high_bound : ∀ i ∈ high, threshold ≤ value i
  empty_threshold : Fintype.card α = 0 → threshold = fallback
  nonempty_threshold : 0 < Fintype.card α → ∃ i, threshold = value i

def rankCut {α : Type*} [LinearOrder α] [Fintype α] (value : α → ℝ) (r : ℕ) (fallback : ℝ)
    (hr : r ≤ Fintype.card α) (hpos : 0 < Fintype.card α → 0 < r) : RankCut α value r fallback := by
  classical
  by_cases hn : 0 < Fintype.card α
  · let R := sizeRank α value
    let j : Fin (Fintype.card α) := ⟨r - 1, by have := hpos hn; omega⟩
    let e := R.enumeration
    refine ⟨value (e j), (Finset.Iic j).map e.toEmbedding, (Finset.Ici j).map e.toEmbedding, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_map, Fin.card_Iic]
      change r - 1 + 1 = r
      have := hpos hn
      omega
    · intro _
      rw [Finset.card_map, Fin.card_Ici]
      change Fintype.card α - (r - 1) = Fintype.card α + 1 - r
      have := hpos hn
      omega
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact R.ordered (Finset.mem_Iic.mp hi)
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact R.ordered (Finset.mem_Ici.mp hi)
    · intro h
      omega
    · exact fun _ => ⟨e j, rfl⟩
  · have hzero : r = 0 := by omega
    exact ⟨fallback, ∅, ∅, by simp [hzero], fun h => (hn h).elim, by simp, by simp, fun _ => rfl, fun h => (hn h).elim⟩

/-- The lower median rank, written with natural division to make the odd/even
split and the empty case explicit. -/
def halfUp (n : ℕ) : ℕ := (n + 1) / 2

theorem halfUp_bounds (n : ℕ) : halfUp n ≤ n ∧ n ≤ 2 * halfUp n ∧
    2 * halfUp n ≤ n + 1 ∧ n + 1 - halfUp n ≥ halfUp n := by
  unfold halfUp
  omega

theorem halfUp_pos {n : ℕ} (hn : 0 < n) : 0 < halfUp n := by
  unfold halfUp
  omega

/-- The one-based lower LT rank `ceil(2h/5)`. Both weak threshold sides can
use the pivot row, but the starter and the mate are different labels. -/
def ltRank (h : ℕ) : ℕ := (2 * h + 4) / 5

theorem ltRank_bounds (h : ℕ) : ltRank h ≤ h ∧ ((2 : ℝ) / 5) * h ≤ (ltRank h : ℝ) ∧
    ((3 : ℝ) / 5) * h ≤ ((h + 1 - ltRank h : ℕ) : ℝ) := by
  have ha : ltRank h ≤ h := by unfold ltRank; omega
  have hb : 2 * h ≤ 5 * ltRank h := by unfold ltRank; omega
  have hc : 3 * h ≤ 5 * (h + 1 - ltRank h) := by unfold ltRank; omega
  have hb' : (2 : ℝ) * h ≤ 5 * (ltRank h : ℝ) := by exact_mod_cast hb
  have hc' : (3 : ℝ) * h ≤ 5 * ((h + 1 - ltRank h : ℕ) : ℝ) := by exact_mod_cast hc
  exact ⟨ha, by linarith only [hb'], by linarith only [hc']⟩

theorem ltRank_pos {h : ℕ} (hh : 0 < h) : 0 < ltRank h := by unfold ltRank; omega

theorem ltRank_eq_ceil (h : ℕ) : ltRank h = ⌈(2 / 5 : ℝ) * (h : ℝ)⌉₊ := by
  cases h with
  | zero => norm_num [ltRank]
  | succ h =>
    have hn : ltRank (h + 1) ≠ 0 := (ltRank_pos (Nat.succ_pos h)).ne'
    symm
    refine (Nat.ceil_eq_iff hn).mpr ⟨?_, (ltRank_bounds _).2.1⟩
    have hs : 5 * (ltRank (h + 1) - 1) < 2 * (h + 1) := by unfold ltRank; omega
    have ht : (5 : ℝ) * ((ltRank (h + 1) - 1 : ℕ) : ℝ) < 2 * ((h + 1 : ℕ) : ℝ) := by exact_mod_cast hs
    linarith only [ht]

theorem halfUp_eq_ceil (t : ℕ) : halfUp t = ⌈(t : ℝ) / 2⌉₊ := by
  cases t with
  | zero => norm_num [halfUp]
  | succ t =>
    have h₀ : halfUp (t + 1) ≠ 0 := (halfUp_pos (Nat.succ_pos t)).ne'
    have h₁ : 2 * (halfUp (t + 1) - 1) < t + 1 := by unfold halfUp; omega
    have h₂ : (2 : ℝ) * ((halfUp (t + 1) - 1 : ℕ) : ℝ) < ((t + 1 : ℕ) : ℝ) := by exact_mod_cast h₁
    have h₃ : ((t + 1 : ℕ) : ℝ) ≤ 2 * (halfUp (t + 1) : ℝ) := by exact_mod_cast (halfUp_bounds (t + 1)).2.1
    exact ((Nat.ceil_eq_iff h₀).mpr ⟨by linarith only [h₂], by linarith only [h₃]⟩).symm

end

end BFAbsolute.Tail
