import BFAbsolute.Tail.Reserve
import BFAbsolute.Tail.Masks

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut

/-- The load of a named bin in the original item clock (zero before it opens). -/
noncomputable abbrev atLoad (I : Instance) (π : Order I) (b t : ℕ) : ℝ := load (stateAfter I π t) b

abbrev itemSize (I : Instance) (π : Order I) (j : Fin I.n) : ℝ := I.size (π j)

noncomputable abbrev dustCut (I : Instance) (π : Order I) : ℕ := cutTime I π (1 / 4)
noncomputable abbrev oldAtCut (I : Instance) (π : Order I) : ℕ := oldCount I π (1 / 4)

private theorem atLoad_le_of_index (I : Instance) (π : Order I) (b t : ℕ)
    (h : b < (stateAfter I π t).length) : atLoad I π b t ≤ 1 := by
  let i : Fin (stateAfter I π t).length := ⟨b, h⟩
  change load (stateAfter I π t) i.val ≤ 1
  rw [load_eq_get _ i]
  exact ((prefix_invariant I π t).1 _ (List.get_mem _ _)).2

theorem atLoad_nonneg (I : Instance) (π : Order I) (b t : ℕ) : 0 ≤ atLoad I π b t := by
  by_cases h : b < (stateAfter I π t).length
  · exact (load_pos_of_lt I π t b h).le
  · unfold atLoad
    rw [load_eq_zero_of_ge _ (Nat.le_of_not_gt h)]

theorem atLoad_le_one (I : Instance) (π : Order I) (b t : ℕ) : atLoad I π b t ≤ 1 := by
  by_cases h : b < (stateAfter I π t).length
  · exact atLoad_le_of_index I π b t h
  · unfold atLoad
    rw [load_eq_zero_of_ge _ (Nat.le_of_not_gt h)]
    exact zero_le_one

theorem index_of_load_pos {I : Instance} {π : Order I} {b t : ℕ} (hp : 0 < atLoad I π b t) :
    b < (stateAfter I π t).length := by
  by_contra! he
  unfold atLoad at hp
  rw [load_eq_zero_of_ge _ he] at hp
  exact (lt_irrefl _) hp

theorem atLoad_mono (I : Instance) (π : Order I) {b t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    atLoad I π b t ≤ atLoad I π b u := by
  unfold atLoad
  rw [load_eq_receipts I π b t (htu.trans hu), load_eq_receipts I π b u hu]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_positions.mpr ((mem_positions.mp hj).trans_le htu)
  · intro j _ _
    split
    · exact (I.size_pos _).le
    · exact le_rfl

theorem sum_distinct_positive_loads {I : Instance} {π : Order I} {a b t : ℕ}
    (ht : t ≤ I.n) (ha : 0 < atLoad I π a t) (hb : 0 < atLoad I π b t) (hne : a ≠ b) :
    1 < atLoad I π a t + atLoad I π b t := by
  let i : Fin (stateAfter I π t).length := ⟨a, index_of_load_pos ha⟩
  let j : Fin (stateAfter I π t).length := ⟨b, index_of_load_pos hb⟩
  change 1 < load (stateAfter I π t) i.val + load (stateAfter I π t) j.val
  rw [load_eq_get _ i, load_eq_get _ j]
  exact pair_load_gt_one I π t ht i j (fun h => hne (congrArg Fin.val h))

theorem same_low_bin {I : Instance} {π : Order I} {a b t : ℕ} (ht : t ≤ I.n)
    (ha : 0 < atLoad I π a t) (hb : 0 < atLoad I π b t)
    (ha' : atLoad I π a t ≤ 1 / 2) (hb' : atLoad I π b t ≤ 1 / 2) : a = b := by
  by_contra hne
  have h := sum_distinct_positive_loads ht ha hb hne
  linarith only [h, ha', hb']

theorem atLoad_succ (I : Instance) (π : Order I) (j : Fin I.n) (b : ℕ) :
    atLoad I π b (j.val + 1) = atLoad I π b j.val + if b = destAt I π j then itemSize I π j else 0 :=
  load_succ I π j b

theorem destination_after (I : Instance) (π : Order I) (j : Fin I.n) :
    atLoad I π (destAt I π j) (j.val + 1) = preLoad I π j + itemSize I π j := by
  rw [atLoad_succ, if_pos rfl]
  rfl

theorem recipient_fits (I : Instance) (π : Order I) (j : Fin I.n) : preLoad I π j + itemSize I π j ≤ 1 := by
  rw [← destination_after]
  exact atLoad_le_one _ _ _ _

/-- If a positive-load bin is feasible, BF uses a bin at least as full. -/
theorem offer_load_le_preLoad {I : Instance} {π : Order I} (j : Fin I.n) {b : ℕ}
    (hpos : 0 < atLoad I π b j.val) (hfit : atLoad I π b j.val + itemSize I π j ≤ 1) :
    atLoad I π b j.val ≤ preLoad I π j := by
  let s := stateAfter I π j.val
  let i : Fin s.length := ⟨b, index_of_load_pos hpos⟩
  change load s i.val + itemSize I π j ≤ 1 at hfit
  change load s i.val ≤ preLoad I π j
  rw [load_eq_get _ i] at hfit ⊢
  cases h : target s (itemSize I π j) with
  | none => exact (not_lt_of_ge hfit ((target_eq_none_iff _ _).mp h i)).elim
  | some a =>
    have hd : destAt I π j = a.val := by
      change ((target s (itemSize I π j)).map Fin.val).getD s.length = a.val
      simp [h]
    unfold preLoad
    rw [hd, load_eq_get _ a]
    exact ((target_eq_some_iff _ _ a).mp h).2.1 i hfit

/-- Once a named bin has no receipt in a clock interval, its load is constant
up to the end. The openness of the bin is not an extra hypothesis. -/
theorem atLoad_stays (I : Instance) (π : Order I) (b : ℕ) {t u : ℕ} (ht : t ≤ u) (hu : u ≤ I.n)
    (hne : ∀ j : Fin I.n, t ≤ j.val → j.val < u → b ≠ destAt I π j) :
    atLoad I π b u = atLoad I π b t := by
  induction u with
  | zero => rw [Nat.eq_zero_of_le_zero ht]
  | succ u ih =>
    by_cases he : t = u + 1
    · rw [he]
    let j : Fin I.n := ⟨u, by omega⟩
    change atLoad I π b (j.val + 1) = _
    have hj : b ≠ destAt I π j := hne j (show t ≤ u by omega) (Nat.lt_succ_self u)
    rw [atLoad_succ, if_neg hj, add_zero]
    exact ih (by omega) (by omega) (fun i hi hi' => hne i hi (by omega))

/-- A bin starting at most half full cannot receive dust after the cut before
its next core. No restrictions on placements into other bins are needed. -/
theorem low_stays_until_core {I : Instance} {π : Order I} (b : ℕ) {t u : ℕ}
    (hcut : dustCut I π ≤ t) (htu : t ≤ u) (hu : u ≤ I.n) (hhalf : atLoad I π b t ≤ 1 / 2)
    (h : ∀ j : Fin I.n, t ≤ j.val → j.val < u → b = destAt I π j → itemSize I π j ≤ 1 / 4) :
    atLoad I π b u = atLoad I π b t := by
  induction u with
  | zero => rw [Nat.eq_zero_of_le_zero htu]
  | succ u ih =>
    by_cases he : t = u + 1
    · rw [he]
    let j : Fin I.n := ⟨u, by omega⟩
    have ht : t ≤ j.val := show t ≤ u by omega
    have hstay := ih ht (by omega) (fun i hi hi' => h i hi (by omega))
    have hne : b ≠ destAt I π j := by
      intro hd
      have hp := after_cut_no_low_dust I π (1 / 4) j (hcut.trans ht) (h j ht (Nat.lt_succ_self _) hd)
      change 1 / 2 < atLoad I π (destAt I π j) u at hp
      rw [← hd, hstay] at hp
      exact (not_lt_of_ge hhalf) hp
    change atLoad I π b (j.val + 1) = _
    rw [atLoad_succ, if_neg hne, add_zero]
    exact hstay

/-- A just-opened medium cannot take dust after the dust cut while it is bare. -/
theorem medium_waits_through_dust {I : Instance} {π : Order I} (j l : Fin I.n) (hjl : j < l)
    (hj : dustCut I π ≤ j.val) (hm : Medium (itemSize I π j)) (hzero : preLoad I π j = 0)
    (hgap : ∀ q : Fin I.n, j < q → q < l → itemSize I π q ≤ 1 / 4) :
    atLoad I π (destAt I π j) l.val = itemSize I π j := by
  let b := destAt I π j
  have hbase : atLoad I π b (j.val + 1) = itemSize I π j := by rw [destination_after, hzero, zero_add]
  have h (u : ℕ) (h₁ : j.val + 1 ≤ u) (h₂ : u ≤ l.val) : atLoad I π b u = itemSize I π j := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases he : u = j.val
      · rw [he, hbase]
      let q : Fin I.n := ⟨u, by have := l.isLt; omega⟩
      have hold := ih (by omega) (by omega)
      have hne : b ≠ destAt I π q := by
        intro hdest
        have hq : cutTime I π (1 / 4) ≤ q.val := by
          change dustCut I π ≤ u
          omega
        have hp := after_cut_no_low_dust I π (1 / 4) q hq
          (hgap q (show j.val < q.val by dsimp [q]; omega) (show q.val < l.val by dsimp [q]; omega))
        change 1 / 2 < atLoad I π (destAt I π q) u at hp
        rw [← hdest, hold] at hp
        exact (not_lt_of_ge hm.2) hp
      change atLoad I π b (q.val + 1) = _
      rw [atLoad_succ, if_neg hne, add_zero]
      exact hold
  exact h l.val (Nat.succ_le_of_lt hjl) le_rfl

/-- Above-half guard with enough final slack for every dust item. -/
structure GuardHere (I : Instance) (π : Order I) (o : ℕ) (b : ℕ) : Prop where
  loaded : 1 / 2 < atLoad I π b o
  final_le : atLoad I π b I.n ≤ 3 / 4

theorem GuardHere.above {I : Instance} {π : Order I} {o b t : ℕ}
    (g : GuardHere I π o b) (ht : o ≤ t) (hn : t ≤ I.n) : 1 / 2 < atLoad I π b t :=
  g.loaded.trans_le (atLoad_mono I π ht hn)

theorem GuardHere.dust_fits {I : Instance} {π : Order I} {o b : ℕ}
    (g : GuardHere I π o b) (j : Fin I.n) (hd : itemSize I π j ≤ 1 / 4) :
    atLoad I π b j.val + itemSize I π j ≤ 1 := by
  have h := (atLoad_mono I π j.isLt.le le_rfl).trans g.final_le
  linarith only [h, hd]

/-- An above-half clean bin stays unchanged if above-half core placements are
excluded and a strictly fuller guard can intercept all dust. -/
theorem clean_under_guard {I : Instance} {π : Order I} {o g b t v : ℕ}
    (hg : GuardHere I π o g) (hot : o ≤ t) (htv : t ≤ v) (hv : v ≤ I.n)
    (hhalf : 1 / 2 < atLoad I π b t) (hless : atLoad I π b t < atLoad I π g t)
    (hquiet : ∀ j : Fin I.n, t ≤ j.val → j.val < v → 1 / 4 < itemSize I π j → preLoad I π j ≤ 1 / 2) :
    atLoad I π b v = atLoad I π b t := by
  induction v with
  | zero => rw [Nat.eq_zero_of_le_zero htv]
  | succ v ih =>
    by_cases he : t = v + 1
    · rw [he]
    let j : Fin I.n := ⟨v, by omega⟩
    have ht : t ≤ j.val := by dsimp [j]; omega
    have hstay := ih (by omega) (by omega) (fun i hi hi' => hquiet i hi (by omega))
    have hne : b ≠ destAt I π j := by
      intro hb
      have hpre : preLoad I π j = atLoad I π b t := by
        change atLoad I π (destAt I π j) v = _
        rw [← hb, hstay]
      by_cases hd : itemSize I π j ≤ 1 / 4
      · have hs := offer_load_le_preLoad j ((by linarith only [hg.above (hot.trans ht) j.isLt.le] : 0 < atLoad I π g j.val)) (hg.dust_fits j hd)
        rw [hpre] at hs
        exact (not_lt_of_ge hs) (hless.trans_le (atLoad_mono I π ht j.isLt.le))
      · have hp := hquiet j ht (Nat.lt_succ_self _) (lt_of_not_ge hd)
        linarith only [hp, hpre, hhalf]
    change atLoad I π b (j.val + 1) = _
    rw [atLoad_succ, if_neg hne, add_zero]
    exact hstay

end BFAbsolute.Tail
