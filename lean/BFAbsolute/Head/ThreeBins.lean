import BFShared
import Mathlib.Tactic.Linarith

/-! Deterministic opening constraints for EXT-3 in the actual labelled Best Fit run. -/

namespace BFAbsolute.ThreeBins

open BFShared
open scoped BigOperators

noncomputable section

/-- Stable natural-number bin index; unopened bins have load zero. -/
def load (s : State) (i : ℕ) : ℝ := s[i]?.getD 0

private theorem load_eq (s : State) (i : Fin s.length) : load s i = s.get i := by
  simp [load, List.get_eq_getElem]

theorem load_step (s : State) (x : ℝ) (b : ℕ) :
    load (step s x) b = load s b +
      if b = ((target s x).map Fin.val).getD s.length then x else 0 := by
  cases ht : target s x with
  | some i =>
    by_cases hb : b = i.val
    · subst b
      simp [load, step, ht, List.get_eq_getElem]
    · simp [load, step, ht, hb, List.getElem?_set_ne (Ne.symm hb)]
  | none =>
    simp only [load, step, ht, Option.map_none, Option.getD_none]
    by_cases hlt : b < s.length
    · simp [List.getElem?_append_left hlt, hlt.ne]
    · have hle := Nat.le_of_not_gt hlt
      rw [List.getElem?_append_right hle, List.getElem?_eq_none hle]
      by_cases he : b = s.length
      · simp [he]
      · have hnil : ([x] : List ℝ)[b - s.length]? = none := by
          apply List.getElem?_eq_none
          simp
          omega
        simp [hnil, he]

theorem load_mono (I : Instance) (π : Order I) (b : ℕ) {t u : ℕ}
    (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b ≤ load (stateAfter I π u) b := by
  induction u with
  | zero => simp [Nat.eq_zero_of_le_zero htu]
  | succ u ih =>
    by_cases h : t = u + 1
    · simp [h]
    · let j : Fin I.n := ⟨u, by omega⟩
      change _ ≤ load (stateAfter I π (j.val + 1)) b
      rw [stateAfter_succ, load_step]
      exact (ih (by omega) (by omega)).trans (le_add_of_nonneg_right (by
        split
        · exact (I.size_pos (π j)).le
        · exact le_rfl))

theorem length_mono (I : Instance) (π : Order I) {t u : ℕ}
    (htu : t ≤ u) (hu : u ≤ I.n) :
    (stateAfter I π t).length ≤ (stateAfter I π u).length := by
  induction u with
  | zero => simp [Nat.eq_zero_of_le_zero htu]
  | succ u ih =>
    by_cases h : t = u + 1
    · simp [h]
    · let j : Fin I.n := ⟨u, by omega⟩
      change _ ≤ (stateAfter I π (j.val + 1)).length
      rw [stateAfter_succ]
      exact (ih (by omega) (by omega)).trans (length_le_step _ _)

theorem sum_mono (I : Instance) (π : Order I) {t u : ℕ}
    (htu : t ≤ u) (hu : u ≤ I.n) :
    (stateAfter I π t).sum ≤ (stateAfter I π u).sum := by
  induction u with
  | zero => simp [Nat.eq_zero_of_le_zero htu]
  | succ u ih =>
    by_cases h : t = u + 1
    · simp [h]
    · let j : Fin I.n := ⟨u, by omega⟩
      change _ ≤ (stateAfter I π (j.val + 1)).sum
      rw [stateAfter_succ, sum_step]
      exact (ih (by omega) (by omega)).trans (le_add_of_nonneg_right (I.size_pos (π j)).le)

/-- Position `j` opens bin `k`, indexed from zero in opening order. -/
def Opens (I : Instance) (π : Order I) (j : Fin I.n) (k : ℕ) : Prop :=
  (stateAfter I π j.val).length = k ∧ target (stateAfter I π j.val) (I.size (π j)) = none

theorem opens_length (I : Instance) (π : Order I) {j : Fin I.n} {k : ℕ}
    (hj : Opens I π j k) : (stateAfter I π (j.val + 1)).length = k + 1 := by
  rw [stateAfter_succ, step, hj.2]
  simp [hj.1]

theorem opens_refuses (I : Instance) (π : Order I) {j : Fin I.n} {k b : ℕ}
    (hj : Opens I π j k) (hb : b < k) :
    1 < load (stateAfter I π j.val) b + I.size (π j) := by
  let i : Fin (stateAfter I π j.val).length := ⟨b, hj.1 ▸ hb⟩
  rw [load_eq _ i]
  exact (target_eq_none_iff _ _).mp hj.2 i

theorem opens_load (I : Instance) (π : Order I) {j : Fin I.n} {k : ℕ}
    (hj : Opens I π j k) : load (stateAfter I π (j.val + 1)) k = I.size (π j) := by
  rw [stateAfter_succ, step, hj.2]
  simp [load, hj.1]

theorem opened_at (I : Instance) (π : Order I) {t k : ℕ} (ht : t ≤ I.n)
    (hk : k < (stateAfter I π t).length) : ∃ j : Fin I.n, j.val < t ∧ Opens I π j k := by
  induction t with
  | zero => simp [stateAfter, runFrom] at hk
  | succ t ih =>
    by_cases h : k < (stateAfter I π t).length
    · obtain ⟨j, hj, ho⟩ := ih (by omega) h
      exact ⟨j, by omega, ho⟩
    · let j : Fin I.n := ⟨t, by omega⟩
      have hs := stateAfter_succ I π j
      change (stateAfter I π (t + 1)) = _ at hs
      rw [hs] at hk
      cases he : target (stateAfter I π j.val) (I.size (π j)) with
      | some i =>
        simp [step, he] at hk
        exact (h hk).elim
      | none =>
        simp [step, he] at hk
        change k < (stateAfter I π t).length + 1 at hk
        exact ⟨j, by simp [j], ⟨by change (stateAfter I π t).length = k; omega, he⟩⟩

private theorem sum_get (s : State) : (∑ i : Fin s.length, s.get i) = s.sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n hn hm
    simp

private theorem remainder_pair (s : State) (a b : Fin s.length) (hab : a ≠ b) :
    let S := ((Finset.univ : Finset (Fin s.length)).erase a).erase b
    S.card + 2 = s.length ∧ (∑ i ∈ S, s.get i) + s.get b + s.get a = s.sum := by
  classical
  have hm : b ∈ (Finset.univ : Finset (Fin s.length)).erase a := by simp [Ne.symm hab]
  have h1 := Finset.card_erase_add_one hm
  have h2 := Finset.card_erase_add_one (Finset.mem_univ a)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  refine ⟨by omega, ?_⟩
  rw [Finset.sum_erase_add _ _ hm, Finset.sum_erase_add _ _ (Finset.mem_univ a), sum_get]

private theorem prefix_total (I : Instance) (π : Order I) {t : ℕ} (ht : t ≤ I.n) :
    (stateAfter I π t).sum ≤ volume I :=
  (sum_mono I π ht le_rfl).trans_eq (final_sum_eq_volume I π)

/-- Strict growth of the minimum of two existing bins costs more than one plus
    the old minimum in the two bins. In particular, ties cannot cause growth. -/
private theorem costly_min_growth (s : State) (x : ℝ) (a b : Fin s.length) (hab : a ≠ b)
    (h : min (s.get a) (s.get b) < min (load (step s x) a) (load (step s x) b)) :
    1 + min (s.get a) (s.get b) < load (step s x) a + load (step s x) b := by
  have oneSide (i j : Fin s.length) (hij : i ≠ j)
      (hg : s.get i < min (load (step s x) i) (load (step s x) j)) :
      1 + s.get i < load (step s x) i + load (step s x) j := by
    have hi := hg.trans_le (min_le_left _ _)
    have hj := hg.trans_le (min_le_right _ _)
    rw [load_step, load_eq _ i] at hi
    have he : i.val = ((target s x).map Fin.val).getD s.length := by
      by_contra hh
      simp [hh] at hi
    have ht : target s x = some i := by
      cases ht : target s x with
      | none => simp [ht, i.isLt.ne] at he
      | some k => simpa [ht, Fin.ext_iff] using he.symm
    have hne : j.val ≠ i.val := fun he => hij (Fin.ext he.symm)
    have hli : load (step s x) i = s.get i + x := by simp [load_step, ht, load_eq]
    have hlj : load (step s x) j = s.get j := by simp [load_step, ht, hne, load_eq]
    rw [hlj] at hj
    have href : 1 < s.get j + x := by
      by_contra! hfit
      exact (not_lt_of_ge ((target_eq_some_iff s x i).mp ht |>.2.1 j hfit)) hj
    rw [hli, hlj]
    linarith
  rcases le_total (s.get a) (s.get b) with ha | hb
  · rw [min_eq_left ha] at h ⊢
    exact oneSide a b hab h
  · rw [min_eq_right hb] at h ⊢
    rw [min_comm] at h
    rw [add_comm (load (step s x) a)]
    exact oneSide b a (Ne.symm hab) h

private theorem pair_at (I : Instance) (π : Order I) {t a b : ℕ} (ht : t ≤ I.n)
    (ha : a < (stateAfter I π t).length) (hb : b < (stateAfter I π t).length) (hab : a ≠ b) :
    1 < load (stateAfter I π t) a + load (stateAfter I π t) b := by
  let i : Fin (stateAfter I π t).length := ⟨a, ha⟩
  let j : Fin (stateAfter I π t).length := ⟨b, hb⟩
  rw [load_eq _ i, load_eq _ j]
  exact pair_load_gt_one I π t ht i j (fun h => hab (congrArg Fin.val h))

private theorem frozen_min (I : Instance) (π : Order I) {a b t v : ℕ} {r : ℝ}
    (ha : a < (stateAfter I π t).length) (hb : b < (stateAfter I π t).length) (hab : a ≠ b)
    (htv : t ≤ v) (hv : v ≤ I.n)
    (hmin : r ≤ min (load (stateAfter I π t) a) (load (stateAfter I π t) b))
    (hcap : load (stateAfter I π v) a + load (stateAfter I π v) b ≤ 1 + r) :
    min (load (stateAfter I π v) a) (load (stateAfter I π v) b) =
      min (load (stateAfter I π t) a) (load (stateAfter I π t) b) := by
  induction v with
  | zero => rw [Nat.eq_zero_of_le_zero htv]
  | succ v ih =>
    by_cases h : t = v + 1
    · rw [h]
    · have ht' : t ≤ v := by omega
      have hv' : v ≤ I.n := by omega
      have hma := load_mono I π a (t := v) (u := v+1) (by omega) hv
      have hmb := load_mono I π b (t := v) (u := v+1) (by omega) hv
      rw [← ih ht' hv' (by linarith only [hcap, hma, hmb])]
      apply le_antisymm _ (min_le_min hma hmb)
      by_contra! hg
      let j : Fin I.n := ⟨v, by omega⟩
      let i₁ : Fin (stateAfter I π v).length := ⟨a, ha.trans_le (length_mono I π ht' hv')⟩
      let i₂ : Fin (stateAfter I π v).length := ⟨b, hb.trans_le (length_mono I π ht' hv')⟩
      have hr := hmin.trans (min_le_min (load_mono I π a ht' hv') (load_mono I π b ht' hv'))
      change _ < min (load (stateAfter I π (j.val+1)) a) (load (stateAfter I π (j.val+1)) b) at hg
      rw [stateAfter_succ, load_eq _ i₁, load_eq _ i₂] at hg
      have hc := costly_min_growth _ _ i₁ i₂ (fun h => hab (congrArg Fin.val h)) hg
      rw [← load_eq _ i₁, ← load_eq _ i₂, ← stateAfter_succ I π j] at hc
      change 1 + min (load (stateAfter I π v) a) (load (stateAfter I π v) b) <
        load (stateAfter I π (v+1)) a + load (stateAfter I π (v+1)) b at hc
      linarith only [hcap, hr, hc]

theorem opens_order (I : Instance) (π : Order I) {x y : Fin I.n} {a b : ℕ}
    (hx : Opens I π x a) (hy : Opens I π y b) (hab : a < b) : x.val < y.val := by
  by_contra! h
  have hm := length_mono I π h x.isLt.le
  rw [hy.1, hx.1] at hm
  omega

/-- Round 16: the minimum of any two already open bins freezes if it is at least
    the fifth opener's size. The four old bins at the fifth opening and the total
    volume bound are the only geometric inputs. -/
theorem fifth_freezes_min (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {y : Fin I.n} (hy : Opens I π y 4) {a b t : ℕ}
    (ht : t ≤ y.val) (ha : a < (stateAfter I π t).length) (hb : b < (stateAfter I π t).length)
    (hab : a ≠ b)
    (hm : I.size (π y) ≤ min (load (stateAfter I π t) a) (load (stateAfter I π t) b)) :
    min (load (stateAfter I π y.val) a) (load (stateAfter I π y.val) b) =
      min (load (stateAfter I π t) a) (load (stateAfter I π t) b) := by
  classical
  have hl := length_mono I π ht y.isLt.le
  let s := stateAfter I π y.val
  let i : Fin s.length := ⟨a, ha.trans_le hl⟩
  let j : Fin s.length := ⟨b, hb.trans_le hl⟩
  let S := ((Finset.univ : Finset (Fin s.length)).erase i).erase j
  obtain ⟨hcard, hsum⟩ := remainder_pair s i j (fun h => hab (congrArg Fin.val h))
  change S.card + 2 = s.length at hcard
  change (∑ k ∈ S, s.get k) + s.get j + s.get i = s.sum at hsum
  have hlen : s.length = 4 := hy.1
  have hrest := Finset.card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨c, d, hcd, hS⟩ := hrest
  rw [hS, Finset.sum_insert (by simp [hcd]), Finset.sum_singleton] at hsum
  have hc := opens_refuses I π hy (b := c.val) (by have := c.isLt; omega)
  have hd := opens_refuses I π hy (b := d.val) (by have := d.isLt; omega)
  change 1 < load s c + I.size (π y) at hc
  change 1 < load s d + I.size (π y) at hd
  rw [load_eq _ c] at hc
  rw [load_eq _ d] at hd
  have hp := (prefix_total I π (Nat.succ_le_of_lt y.isLt)).trans hv
  rw [stateAfter_succ, sum_step] at hp
  change s.sum + I.size (π y) ≤ 3 at hp
  refine frozen_min I π ha hb hab ht y.isLt.le hm ?_
  change load s i + load s j ≤ 1 + I.size (π y)
  rw [load_eq _ i, load_eq _ j]
  linarith only [hsum, hc, hd, hp]

/-- Round 16 forbidden interval: a noninitial bin opening before the fifth
    cannot have opener size in the closed interval `[y, 1-y]`. -/
theorem fifth_forbidden_interval (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {x y : Fin I.n} {k : ℕ} (hx : Opens I π x k) (hy : Opens I π y 4)
    (hk : 0 < k) (hk' : k < 4) (hxy : I.size (π y) ≤ I.size (π x)) :
    1 < I.size (π x) + I.size (π y) := by
  by_contra! hfit
  have ht : x.val + 1 ≤ y.val := opens_order I π hx hy hk'
  have hx0 := opens_refuses I π hx hk
  have hmx := load_mono I π 0 (Nat.le_succ x.val) (Nat.succ_le_of_lt x.isLt)
  have hsy := opens_load I π hx
  have hlen := opens_length I π hx
  have hm : I.size (π y) ≤ min (load (stateAfter I π (x.val+1)) 0)
      (load (stateAfter I π (x.val+1)) k) := by
    rw [hsy, le_min_iff]
    exact ⟨by linarith only [hx0, hmx, hfit], hxy⟩
  have hz := fifth_freezes_min I π hv hy ht (a := 0) (b := k)
    (by omega) (by omega) (by omega) hm
  have h0 := opens_refuses I π hy (b := 0) (by omega)
  have h1 := opens_refuses I π hy hk'
  have hlt : 1 - I.size (π y) < min (load (stateAfter I π y.val) 0)
      (load (stateAfter I π y.val) k) := lt_min (by linarith only [h0]) (by linarith only [h1])
  rw [hz, hsy] at hlt
  have := hlt.trans_le (min_le_right _ _)
  linarith only [this, hfit]

private theorem five_split (s : State) (hlen : s.length = 5) (a b : Fin s.length) (hab : a ≠ b) :
    ∃ c d e : Fin s.length, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ c ≠ b ∧
      s.get c + s.get d + s.get e + s.get b + s.get a = s.sum := by
  classical
  let S := ((Finset.univ : Finset (Fin s.length)).erase a).erase b
  obtain ⟨hcard, hsum⟩ := remainder_pair s a b hab
  change S.card + 2 = s.length at hcard
  change (∑ i ∈ S, s.get i) + s.get b + s.get a = s.sum at hsum
  obtain ⟨c, d, e, hcd, hce, hde, heq⟩ := Finset.card_eq_three.mp (show S.card = 3 by omega)
  rw [heq, Finset.sum_insert (by simp [hcd, hce]), Finset.sum_insert (by simp [hde]),
    Finset.sum_singleton] at hsum
  have hc : c ∈ S := by rw [heq]; simp
  exact ⟨c, d, e, hcd, hce, hde, (Finset.mem_erase.mp hc).1, by linarith only [hsum]⟩

private theorem low_five_load_and_pair (I : Instance) (π : Order I) {t : ℕ}
    (ht : t ≤ I.n) (hlen : (stateAfter I π t).length = 5)
    (hvol : (stateAfter I π t).sum < 8 / 3) :
    (∀ a < (stateAfter I π t).length, load (stateAfter I π t) a < 2 / 3) ∧
    (∀ a b, a < (stateAfter I π t).length → b < (stateAfter I π t).length → a ≠ b →
      load (stateAfter I π t) a + load (stateAfter I π t) b ≤ 1 + 1 / 3) := by
  let s := stateAfter I π t
  have sep (i j : Fin s.length) (h : i ≠ j) : 1 < s.get i + s.get j :=
    pair_load_gt_one I π t ht i j h
  constructor
  · intro a ha
    let i : Fin s.length := ⟨a, ha⟩
    let j : Fin s.length := ⟨if a = 0 then 1 else 0, by change _ < (stateAfter I π t).length; split <;> omega⟩
    have hij : i ≠ j := by
      intro h
      have hval : a = if a = 0 then 1 else 0 := congrArg Fin.val h
      split at hval <;> omega
    obtain ⟨c, d, e, _, _, hde, hcj, hs⟩ := five_split s hlen i j hij
    have hp := sep c j hcj
    have hq := sep d e hde
    change load s i < 2 / 3
    rw [load_eq]
    change s.sum < 8 / 3 at hvol
    linarith only [hp, hq, hs, hvol]
  · intro a b ha hb hab
    let i : Fin s.length := ⟨a, ha⟩
    let j : Fin s.length := ⟨b, hb⟩
    obtain ⟨c, d, e, hcd, hce, hde, _, hs⟩ :=
      five_split s hlen i j (fun h => hab (congrArg Fin.val h))
    have hp := sep c d hcd
    have hq := sep c e hce
    have hr := sep d e hde
    change load s i + load s j ≤ 1 + 1 / 3
    rw [load_eq, load_eq]
    change s.sum < 8 / 3 at hvol
    linarith only [hp, hq, hr, hs, hvol]

private theorem incompatible_at_low_five (I : Instance) (π : Order I) {t : ℕ}
    (ht : t ≤ I.n) (hlen : (stateAfter I π t).length = 5)
    (hvol : (stateAfter I π t).sum < 8 / 3) {x y : Fin I.n} {a b : ℕ}
    (hx : Opens I π x a) (hy : Opens I π y b) (ha : 0 < a) (hab : a < b) (hyt : y.val < t) :
    1 < I.size (π x) + I.size (π y) := by
  obtain ⟨hload, hpair⟩ := low_five_load_and_pair I π ht hlen hvol
  have before : x.val + 1 ≤ y.val := opens_order I π hx hy hab
  have hlenx := opens_length I π hx
  have h0b : 0 < b := by omega
  have hrefx := opens_refuses I π hx (b := 0) ha
  have hmx := load_mono I π 0 (Nat.le_succ x.val) (Nat.succ_le_of_lt x.isLt)
  have hrefy := opens_refuses I π hy (b := 0) h0b
  have hl := length_mono I π (show y.val + 1 ≤ t from Nat.succ_le_of_lt hyt) ht
  have hly := opens_length I π hy
  have hq := hload 0 (by omega)
  have hq' := hload a (by omega)
  have hta := load_mono I π a (show x.val + 1 ≤ t by omega) ht
  have hxload := opens_load I π hx
  have hx_gt : 1 / 3 < I.size (π x) := by
    have hx0 := load_mono I π 0 (show x.val ≤ t by omega) ht
    linarith only [hrefx, hx0, hq]
  have hx_lt : I.size (π x) < 2 / 3 := by linarith only [hq', hta, hxload]
  have hmin : (1 : ℝ) / 3 ≤ min (load (stateAfter I π (x.val+1)) 0)
      (load (stateAfter I π (x.val+1)) a) := by
    rw [le_min_iff, hxload]
    exact ⟨by linarith only [hrefx, hmx, hx_lt], hx_gt.le⟩
  have hcap := hpair 0 a (by omega) (by omega) (by omega)
  have hma := load_mono I π a (show y.val ≤ t by omega) ht
  have hm0 := load_mono I π 0 (show y.val ≤ t by omega) ht
  have hf := frozen_min I π (a := 0) (b := a) (by omega) (by omega) (by omega)
    before y.isLt.le hmin (by linarith only [hcap, hma, hm0])
  have hra := opens_refuses I π hy hab
  have hm : 1 - I.size (π y) < min (load (stateAfter I π y.val) 0)
      (load (stateAfter I π y.val) a) := lt_min (by linarith only [hrefy]) (by linarith only [hra])
  rw [hf, hxload] at hm
  have := hm.trans_le (min_le_right _ _)
  linarith only [this]

theorem fit_if_same_row (I : Instance) {f : Label I → Fin 3}
    (hf : ∀ j, rowLoad I f j ≤ 1) {a b : Label I} (hab : a ≠ b) (h : f a = f b) :
    I.size a + I.size b ≤ 1 := by
  classical
  have hsub : ({a, b} : Finset (Label I)) ⊆ Finset.univ.filter (fun i => f i = f b) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [h]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub (fun i _ _ => (I.size_pos i).le)
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hs
  exact hs.trans (hf _)

/-- Round 19, fifth-bin endpoint: no non-small item is read after the fifth
    opener. This uses a feasible three-row packing, not an extra size or pairing
    assumption, and thus holds in particular when there are six non-small items. -/
theorem fifth_no_later_non_small (I : Instance) (π : Order I) (hpack : Feasible I 3)
    {y z : Fin I.n} (hy : Opens I π y 4) (hyz : y.val < z.val) : I.size (π z) ≤ 1 / 3 := by
  classical
  by_contra! hz
  let t := y.val + 1
  have ht : t ≤ I.n := Nat.succ_le_of_lt y.isLt
  have hlen : (stateAfter I π t).length = 5 := opens_length I π hy
  have hp := (prefix_total I π (Nat.succ_le_of_lt z.isLt)).trans (volume_le_of_feasible I hpack)
  rw [stateAfter_succ, sum_step] at hp
  change (stateAfter I π z.val).sum + I.size (π z) ≤ (3 : ℝ) at hp
  have hm := sum_mono I π (show t ≤ z.val by omega) z.isLt.le
  have hvol : (stateAfter I π t).sum < 8 / 3 := by linarith only [hp, hm, hz]
  have hex (i : Fin 4) : ∃ j : Fin I.n, j.val < t ∧ Opens I π j (i.val + 1) :=
    opened_at I π ht (by rw [hlen]; have := i.isLt; omega)
  choose p hp using hex
  obtain ⟨f, hf⟩ := hpack
  let g : Fin 4 → Fin 3 := fun i => f (π (p i))
  have hinc (i j : Fin 4) (hij : i < j) : g i ≠ g j := by
    have hrank : i.val + 1 < j.val + 1 := Nat.succ_lt_succ hij
    have hpos := opens_order I π (hp i).2 (hp j).2 hrank
    have hne : π (p i) ≠ π (p j) := fun h => (Nat.ne_of_lt hpos) (congrArg Fin.val (π.injective h))
    have hbig := incompatible_at_low_five I π ht hlen hvol (hp i).2 (hp j).2
      (by omega) hrank (hp j).1
    exact fun h => (not_le_of_gt hbig) (fit_if_same_row I hf hne h)
  have hinj : Function.Injective g := by
    intro i j hh
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact hinc i j hij hh
    · exact hinc j i hji hh.symm
  have hcard := Fintype.card_le_of_injective g hinj
  simp at hcard

theorem sum_load_at (s : State) {k : ℕ} (hk : s.length = k) :
    s.sum = ∑ i : Fin k, load s i := by
  subst k
  rw [← sum_get s]
  exact Finset.sum_congr rfl (fun i _ => (load_eq s i).symm)

private theorem fifth_old_light (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {y : Fin I.n} (hy : Opens I π y 4) : ∃ a : ℕ, a < 3 ∧
      load (stateAfter I π (y.val + 1)) a < 2 / 3 := by
  have ht : y.val + 1 ≤ I.n := Nat.succ_le_of_lt y.isLt
  have hl := opens_length I π hy
  have hs := sum_load_at _ hl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hs
  have hp := pair_at I π ht (a := 3) (b := 4) (by omega) (by omega) (by decide)
  have hsum := (prefix_total I π ht).trans hv
  by_contra! he
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  linarith only [hs, hp, hsum, h0, h1, h2]

/-- An actual five-bin run with total volume at most three has non-small
    fourth and fifth openers. -/
theorem fourth_fifth_non_small (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {x y : Fin I.n} (hx : Opens I π x 3) (hy : Opens I π y 4) :
    1 / 3 < I.size (π x) ∧ 1 / 3 < I.size (π y) := by
  have ht : y.val + 1 ≤ I.n := Nat.succ_le_of_lt y.isLt
  have hxy := opens_order I π hx hy (by decide)
  obtain ⟨a, ha, hla⟩ := fifth_old_light I π hv hy
  have hra := opens_refuses I π hx ha
  have hma := load_mono I π a (show x.val ≤ y.val + 1 by omega) ht
  refine ⟨by linarith only [hla, hra, hma], ?_⟩
  have hl := opens_length I π hy
  have hs := sum_load_at _ hl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hs
  have hsum := (prefix_total I π ht).trans hv
  have hold (i : ℕ) (hi : i < 4) : 1 < load (stateAfter I π (y.val + 1)) i + I.size (π y) :=
    (opens_refuses I π hy hi).trans_le (add_le_add_right (load_mono I π i (Nat.le_succ y.val) ht) _)
  have h0 := hold 0 (by decide)
  have h1 := hold 1 (by decide)
  have h2 := hold 2 (by decide)
  have h3 := hold 3 (by decide)
  have h4 := opens_load I π hy
  linarith only [hs, hsum, h0, h1, h2, h3, h4]

/-- With compatible fourth and fifth openers, the fourth bin must receive a
    non-small item between them. This form also covers the adjacency corollary. -/
theorem fourth_fifth_incompatible_of_small_receipts (I : Instance) (π : Order I)
    (hv : volume I ≤ 3) {x y : Fin I.n} (hx : Opens I π x 3) (hy : Opens I π y 4)
    (hsmall : ∀ j : Fin I.n, x.val < j.val → j.val < y.val →
      destAt I π j = 3 → I.size (π j) ≤ 1 / 3) :
    1 < I.size (π x) + I.size (π y) := by
  by_contra! hfit
  have hlt : I.size (π x) < I.size (π y) := by
    by_contra! hge
    exact (not_lt_of_ge hfit) (fifth_forbidden_interval I π hv hx hy (by decide) (by decide) hge)
  obtain ⟨a, ha, hla⟩ := fifth_old_light I π hv hy
  have hax := opens_refuses I π hx ha
  have ht : y.val + 1 ≤ I.n := Nat.succ_le_of_lt y.isLt
  have hlen := opens_length I π hx
  have hxy := opens_order I π hx hy (by decide)
  have no_grow (t : ℕ) (hx' : x.val + 1 ≤ t) (hy' : t ≤ y.val) :
      load (stateAfter I π t) 3 = I.size (π x) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases he : t = x.val
      · subst t
        exact opens_load I π hx
      · let j : Fin I.n := ⟨t, by omega⟩
        have hi := ih (by omega) (by omega)
        have hm := length_mono I π (show x.val + 1 ≤ t by omega) (show t ≤ I.n by omega)
        have hat : a < (stateAfter I π t).length := by omega
        have h3t : 3 < (stateAfter I π t).length := by omega
        let ai : Fin (stateAfter I π t).length := ⟨a, hat⟩
        let bi : Fin (stateAfter I π t).length := ⟨3, h3t⟩
        have hf (hd : destAt I π j = 3) : (stateAfter I π t).get ai + I.size (π j) ≤ 1 := by
          rw [← load_eq _ ai]
          have hn := load_mono I π a (show t ≤ y.val + 1 by omega) ht
          have hs := hsmall j (by change x.val < t; omega) (by change t < y.val; omega) hd
          change load (stateAfter I π t) a + I.size (π j) ≤ 1
          linarith only [hn, hs, hla]
        have hfull : (stateAfter I π t).get bi < (stateAfter I π t).get ai := by
          rw [← load_eq _ ai, ← load_eq _ bi]
          change load (stateAfter I π t) 3 < load (stateAfter I π t) a
          have hn := load_mono I π a (show x.val ≤ t by omega) (show t ≤ I.n by omega)
          linarith only [hn, hi, hlt, hfit, hax]
        have hnot : 3 ≠ ((target (stateAfter I π t) (I.size (π j))).map Fin.val).getD
            (stateAfter I π t).length := by
          intro h
          cases heq : target (stateAfter I π t) (I.size (π j)) with
          | none => simp [heq, h3t.ne] at h
          | some i =>
            have eq : i = bi := Fin.ext (by simpa [heq, bi] using h.symm)
            subst i
            exact (not_lt_of_ge ((target_eq_some_iff _ _ bi).mp heq |>.2.1 ai (hf h.symm))) hfull
        change load (stateAfter I π (j.val+1)) 3 = _
        rw [stateAfter_succ, load_step, if_neg hnot, add_zero, hi]
  have hn := no_grow y.val hxy le_rfl
  have hr := opens_refuses I π hy (b := 3) (by decide)
  linarith only [hn, hr, hfit]

/-- Round 16 adjacency corollary. -/
theorem fourth_fifth_incompatible_of_small_between (I : Instance) (π : Order I)
    (hv : volume I ≤ 3) {x y : Fin I.n} (hx : Opens I π x 3) (hy : Opens I π y 4)
    (hsmall : ∀ j : Fin I.n, x.val < j.val → j.val < y.val → I.size (π j) ≤ 1 / 3) :
    1 < I.size (π x) + I.size (π y) :=
  fourth_fifth_incompatible_of_small_receipts I π hv hx hy (fun j hxj hjy _ => hsmall j hxj hjy)

-- Sum over an interval of the actual arrival clock; in particular this can
-- bound the volume still unread when the fourth opening occurs.
def positions (I : Instance) (t : ℕ) : Finset (Fin I.n) := Finset.univ.filter (·.val < t)

private theorem positions_succ (I : Instance) (j : Fin I.n) :
    positions I (j.val + 1) = insert j (positions I j.val) := by
  ext k
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases he : k.val = j.val
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl | h) <;> omega

theorem prefix_volume (I : Instance) (π : Order I) {t : ℕ} (ht : t ≤ I.n) :
    (stateAfter I π t).sum = ∑ j ∈ positions I t, I.size (π j) := by
  induction t with
  | zero => simp [stateAfter, runFrom, positions]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change (stateAfter I π (j.val+1)).sum = _
    rw [stateAfter_succ, sum_step, ih (by omega), positions_succ I j, Finset.sum_insert (by simp [positions, j])]
    exact add_comm _ _

/-- The strict pair inequality rules out six bins on total volume at most three. -/
theorem bins_le_five (I : Instance) (π : Order I) (hv : volume I ≤ 3) : bins I π ≤ 5 := by
  by_contra! h
  change 5 < (stateAfter I π I.n).length at h
  obtain ⟨j, _, hj⟩ := opened_at I π le_rfl h
  have ht : j.val + 1 ≤ I.n := Nat.succ_le_of_lt j.isLt
  have hl := opens_length I π hj
  have hs := sum_load_at _ hl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hs
  have h01 := pair_at I π ht (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have h23 := pair_at I π ht (a := 2) (b := 3) (by omega) (by omega) (by decide)
  have h45 := pair_at I π ht (a := 4) (b := 5) (by omega) (by omega) (by decide)
  have hsum := (prefix_total I π ht).trans hv
  linarith only [hs, hsum, h01, h23, h45]

/-- At the fourth opening, at most four as-yet-unread items (including the
    opener itself) can be non-small. Thus if there are six non-small labels,
    the fourth opener is not among the first two of them. -/
theorem fourth_unread_non_small_card_le_four (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {x : Fin I.n} (hx : Opens I π x 3) :
    (Finset.univ.filter (fun j : Fin I.n => x.val ≤ j.val ∧ (1 : ℝ) / 3 < I.size (π j))).card ≤ 4 := by
  classical
  let S := Finset.univ.filter (fun j : Fin I.n => x.val ≤ j.val ∧ (1 : ℝ) / 3 < I.size (π j))
  change S.card ≤ 4
  by_contra! h
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum : (∑ _ ∈ S, (1 : ℝ) / 3) < ∑ j ∈ S, I.size (π j) := by
    exact Finset.sum_lt_sum_of_nonempty hS (fun j hj => (Finset.mem_filter.mp hj).2.2)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (5 : ℝ) ≤ S.card := by exact_mod_cast (show 5 ≤ S.card by omega)
  have hdisj : Disjoint (positions I x.val) S := Finset.disjoint_left.mpr (by
    intro j hj hjs
    have hlt : j.val < x.val := by simpa [positions] using hj
    have hle := (Finset.mem_filter.mp hjs).2.1
    omega)
  have hall : ∑ j ∈ positions I x.val ∪ S, I.size (π j) ≤ volume I := by
    calc
      _ ≤ ∑ j : Fin I.n, I.size (π j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (I.size_pos _).le)
      _ = _ := Equiv.sum_comp π I.size
  rw [Finset.sum_union hdisj, ← prefix_volume I π x.isLt.le] at hall
  have hs := sum_load_at _ hx.1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hs
  have h01 := pair_at I π x.isLt.le (a := 0) (b := 1) (by rw [hx.1]; decide) (by rw [hx.1]; decide) (by decide)
  have h02 := pair_at I π x.isLt.le (a := 0) (b := 2) (by rw [hx.1]; decide) (by rw [hx.1]; decide) (by decide)
  have h12 := pair_at I π x.isLt.le (a := 1) (b := 2) (by rw [hx.1]; decide) (by rw [hx.1]; decide) (by decide)
  linarith only [hs, hall, hv, h01, h02, h12, hsum, hcard]

open scoped Classical in
/-- The two extreme compatibility inequalities for six sorted distinct
    non-small labels follow from any feasible three-row packing. The packing
    is used only to extract pairs, not to move or repack small items. -/
theorem six_sorted_compatible (I : Instance) (hpack : Feasible I 3)
    (a : Fin 6 ↪ Label I) (hbig : ∀ i, (1 : ℝ) / 3 < I.size (a i))
    (hmono : Monotone (fun i => I.size (a i))) :
    I.size (a 0) + I.size (a 5) ≤ 1 ∧ I.size (a 1) + I.size (a 4) ≤ 1 := by
  obtain ⟨f, hf⟩ := hpack
  let g : Fin 6 → Fin 3 := f ∘ a
  let S (j : Fin 3) : Finset (Fin 6) := Finset.univ.filter (fun i => g i = j)
  have hmem (j : Fin 3) (i : Fin 6) : i ∈ S j ↔ g i = j := by simp [S]
  have hle (j : Fin 3) : (S j).card ≤ 2 := by
    by_contra! h
    have hsub : (S j).map a ⊆ Finset.univ.filter (fun i => f i = j) := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem j k).mp hk⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub (fun i _ _ => (I.size_pos i).le)
    rw [Finset.sum_map] at hs
    have hrow := (hs.trans (hf j) : (∑ i ∈ S j, I.size (a i)) ≤ 1)
    have hbigsum : (∑ _ ∈ S j, (1 : ℝ) / 3) < ∑ i ∈ S j, I.size (a i) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => hbig i)
    rw [Finset.sum_const, nsmul_eq_mul] at hbigsum
    have hcard : (3 : ℝ) ≤ (S j).card := by exact_mod_cast (show 3 ≤ (S j).card by omega)
    linarith only [hrow, hbigsum, hcard]
  have hsum : ∑ j : Fin 3, (S j).card = 6 := by
    have hs := Finset.sum_fiberwise Finset.univ g (fun _ => (1 : ℕ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, S] using hs
  have heq (j : Fin 3) : (S j).card = 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change (S 0).card + ((S 1).card + (S 2).card) = 6 at hsum
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
      have hh := j.isLt
      by_contra! h
      obtain ⟨he0, he1, he2⟩ := h
      have hv0 : j.val ≠ 0 := fun h => he0 (Fin.ext h)
      have hv1 : j.val ≠ 1 := fun h => he1 (Fin.ext h)
      have hv2 : j.val ≠ 2 := fun h => he2 (Fin.ext h)
      omega
    rcases hj with rfl | rfl | rfl <;> omega
  have partner (i : Fin 6) : ∃ j : Fin 6, j ≠ i ∧ g j = g i ∧ I.size (a j) + I.size (a i) ≤ 1 := by
    obtain ⟨j, k, hjk, he⟩ := Finset.card_eq_two.mp (heq (g i))
    have hi := (hmem (g i) i).mpr rfl
    rw [he] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h : g k = g i := (hmem _ _).mp (by simp [he])
      exact ⟨k, hjk.symm, h, fit_if_same_row I hf (fun he => hjk.symm (a.injective he)) h⟩
    · have h : g j = g i := (hmem _ _).mp (by simp [he])
      exact ⟨j, hjk, h, fit_if_same_row I hf (fun he => hjk (a.injective he)) h⟩
  constructor
  · obtain ⟨j, _, _, hj⟩ := partner 5
    have hmono' := hmono (show (0 : Fin 6) ≤ j from Fin.zero_le j)
    linarith only [hmono', hj]
  · by_contra! h
    obtain ⟨j, _, hgj, hj⟩ := partner 4
    obtain ⟨k, _, hgk, hk⟩ := partner 5
    have h45 := hmono (show (4 : Fin 6) ≤ 5 by decide)
    have hzero (l : Fin 6) (hl : I.size (a l) + I.size (a 4) ≤ 1) : l = 0 := by
      by_contra hne
      have hv : l.val ≠ 0 := fun hv => hne (Fin.ext hv)
      have hm := hmono (show (1 : Fin 6) ≤ l by change 1 ≤ l.val; omega)
      linarith only [h, hl, hm]
    have hj0 := hzero j hj
    have hk0 := hzero k (by linarith only [h45, hk])
    subst j
    subst k
    have hsub : ({0, 4, 5} : Finset (Fin 6)) ⊆ S (g 0) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact (hmem _ _).mpr rfl
      · exact (hmem _ _).mpr hgj.symm
      · exact (hmem _ _).mpr hgk.symm
    have hc := Finset.card_le_card hsub
    rw [heq] at hc
    have he : ({0, 4, 5} : Finset (Fin 6)).card = 3 := by decide
    omega

/-- In the rank permutation (arrival rank to size rank), these are exactly
    the two disjoint good events of the approved six-label argument. -/
def SixGood (σ : Equiv.Perm (Fin 6)) : Prop :=
  σ 5 = 0 ∨ (σ 5 = 1 ∧ (σ 0 = 5 ∨ σ 1 = 5) ∧ (σ 0 = 0 ∨ σ 1 = 0 ∨ σ 4 = 0))

/-- Deterministic six-label conclusion. The two enumerations expose only the
    six non-small labels and their relative ranks, not small-item geometry. -/
theorem bins_le_four_of_six_good (I : Instance) (π : Order I) (hpack : Feasible I 3)
    (a : Fin 6 ↪ Label I) (p : Fin 6 ↪ Fin I.n) (σ : Equiv.Perm (Fin 6))
    (hbig : ∀ i, (1 : ℝ) / 3 < I.size (a i)) (hsize : Monotone (fun i => I.size (a i)))
    (hpos : StrictMono p) (hmatch : ∀ i, π (p i) = a (σ i))
    (hcover : ∀ j : Fin I.n, (1 : ℝ) / 3 < I.size (π j) → ∃ i, p i = j)
    (hgood : SixGood σ) : bins I π ≤ 4 := by
  classical
  have hv : volume I ≤ 3 := volume_le_of_feasible I hpack
  by_contra! hbad
  change 4 < (stateAfter I π I.n).length at hbad
  obtain ⟨x, _, hx⟩ := opened_at I π le_rfl (show 3 < (stateAfter I π I.n).length by omega)
  obtain ⟨y, _, hy⟩ := opened_at I π le_rfl hbad
  obtain ⟨hxb, hyb⟩ := fourth_fifth_non_small I π hv hx hy
  obtain ⟨i, hi⟩ := hcover x hxb
  obtain ⟨j, hj⟩ := hcover y hyb
  have h5y : p 5 = y := by
    by_contra hn
    have hj5 : j < 5 := by
      have hne : j.val ≠ 5 := fun h => hn (by rw [← hj, show j = 5 from Fin.ext h])
      change j.val < 5
      have := j.isLt
      omega
    have hlt : y.val < (p 5).val := by rw [← hj]; exact hpos hj5
    have hsmall := fifth_no_later_non_small I π hpack hy hlt
    rw [hmatch] at hsmall
    exact (not_lt_of_ge hsmall) (hbig _)
  have h2i : 2 ≤ i.val := by
    by_contra! hie
    let S := Finset.univ.filter (fun j : Fin I.n => x.val ≤ j.val ∧ (1 : ℝ) / 3 < I.size (π j))
    let q : Fin 5 ↪ Fin I.n := ⟨fun l => p l.succ,
      fun k l h => Fin.ext (Nat.succ.inj (congrArg Fin.val (p.injective h)))⟩
    have hsub : Finset.univ.map q ⊆ S := by
      intro l hl
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hi]
        exact hpos.monotone (show i ≤ k.succ by change i.val ≤ k.val + 1; omega)
      · change 1 / 3 < I.size (π (p k.succ))
        rw [hmatch]
        exact hbig _
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
    have hcap : S.card ≤ 4 := fourth_unread_non_small_card_le_four I π hv hx
    omega
  have hhx : I.size (π x) = I.size (a (σ i)) := by rw [← hi, hmatch]
  have hhy : I.size (π y) = I.size (a (σ 5)) := by rw [← h5y, hmatch]
  obtain ⟨h05, h14⟩ := six_sorted_compatible I hpack a hbig hsize
  rcases hgood with hzero | ⟨hone, htop, hbot⟩
  · rw [hzero] at hhy
    have hl := hsize (show (0 : Fin 6) ≤ σ i from Fin.zero_le _)
    have hu := hsize (show σ i ≤ (5 : Fin 6) by change (σ i).val ≤ 5; have := (σ i).isLt; omega)
    have hcontra := fifth_forbidden_interval I π hv hx hy (by decide) (by decide) (by linarith only [hhx, hhy, hl])
    linarith only [hhx, hhy, hu, h05, hcontra]
  · rw [hone] at hhy
    have hne_top : σ i ≠ 5 := by
      intro he
      have hne0 : i ≠ 0 := by intro e; rw [e] at h2i; exact (by decide : ¬ 2 ≤ (0 : Fin 6).val) h2i
      have hne1 : i ≠ 1 := by intro e; rw [e] at h2i; exact (by decide : ¬ 2 ≤ (1 : Fin 6).val) h2i
      rcases htop with h0 | h1
      · exact hne0 (σ.injective (he.trans h0.symm))
      · exact hne1 (σ.injective (he.trans h1.symm))
    by_cases hib : σ i = 0
    · have hi4 : i = 4 := by
        rcases hbot with h0 | h1 | h4
        · rw [σ.injective (hib.trans h0.symm)] at h2i
          exact (by decide : ¬ 2 ≤ (0 : Fin 6).val) h2i |>.elim
        · rw [σ.injective (hib.trans h1.symm)] at h2i
          exact (by decide : ¬ 2 ≤ (1 : Fin 6).val) h2i |>.elim
        · exact σ.injective (hib.trans h4.symm)
      have hsmall (k : Fin I.n) (hxk : x.val < k.val) (hky : k.val < y.val) : I.size (π k) ≤ 1 / 3 := by
        by_contra! hk
        obtain ⟨l, hl⟩ := hcover k hk
        rw [← hi, hi4, ← hl] at hxk
        rw [← hl, ← h5y] at hky
        have hl4 := hpos.lt_iff_lt.mp (show p 4 < p l from hxk)
        have hl5 := hpos.lt_iff_lt.mp (show p l < p 5 from hky)
        change 4 < l.val at hl4
        change l.val < 5 at hl5
        omega
      have hcontra := fourth_fifth_incompatible_of_small_between I π hv hx hy hsmall
      rw [hib] at hhx
      have h15 := hsize (show (1 : Fin 6) ≤ 5 by decide)
      linarith only [hhx, hhy, h15, h05, hcontra]
    · have hb : (σ i).val ≠ 0 := fun h => hib (Fin.ext h)
      have ht : (σ i).val ≠ 5 := fun h => hne_top (Fin.ext h)
      have hlt := (σ i).isLt
      have hl := hsize (show (1 : Fin 6) ≤ σ i by change 1 ≤ (σ i).val; omega)
      have hu := hsize (show σ i ≤ (4 : Fin 6) by change (σ i).val ≤ 4; omega)
      have hcontra := fifth_forbidden_interval I π hv hx hy (by decide) (by decide) (by linarith only [hhx, hhy, hl])
      linarith only [hhx, hhy, hu, h14, hcontra]

instance (σ : Equiv.Perm (Fin 6)) : Decidable (SixGood σ) := by
  unfold SixGood
  infer_instance

/-- Exact finite count of the two disjoint rank events, using a duplicate-free
    list of all permutations and kernel reduction of its filter. -/
theorem six_good_card : (Finset.univ.filter SixGood).card = 144 := by
  let l := permsOfList (List.finRange 6)
  let P : Finset (Equiv.Perm (Fin 6)) := ⟨l, nodup_permsOfList (List.nodup_finRange 6)⟩
  have he : Finset.univ = P := by
    ext σ
    simp only [Finset.mem_univ, true_iff]
    change σ ∈ l
    exact mem_permsOfList_of_mem (fun i _ => List.mem_finRange i)
  rw [he]
  change (l.filter (fun σ => decide (SixGood σ))).length = 144
  decide +kernel

/-- Final averaging step for the six-label path, stated on a set of actual
    labelled orders so that the projection counting obligation is explicit. -/
theorem expectedBins_le_of_good_count (I : Instance) (hv : volume I ≤ 3)
    (G : Finset (Order I)) (hG : ∀ π ∈ G, bins I π ≤ 4)
    (hc : Fintype.card (Order I) ≤ 5 * G.card) : expectedBins I ≤ (24 / 5 : ℝ) := by
  classical
  have hp (π : Order I) : (bins I π : ℝ) ≤ 5 - (if π ∈ G then 1 else 0) := by
    by_cases hh : π ∈ G
    · have he : (bins I π : ℝ) ≤ 4 := by exact_mod_cast hG π hh
      simp only [if_pos hh]
      linarith only [he]
    · have he : (bins I π : ℝ) ≤ 5 := by exact_mod_cast bins_le_five I π hv
      simpa [hh] using he
  have hs := Finset.sum_le_sum (fun π (_ : π ∈ Finset.univ) => hp π)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hf : Finset.univ.filter (· ∈ G) = G := by ext π; simp
  rw [hf] at hs
  have hc' : (Fintype.card (Order I) : ℝ) ≤ 5 * (G.card : ℝ) := by exact_mod_cast hc
  unfold expectedBins permMean
  apply (div_le_iff₀ (perm_card_pos I)).2
  linarith only [hs, hc']

theorem opens_dest (I : Instance) (π : Order I) {j : Fin I.n} {k : ℕ}
    (h : Opens I π j k) : destAt I π j = k := by
  simp [destAt, h.2, h.1]

/-- Three actual open bins have strictly more than one and a half units of load. -/
theorem three_load_gt_midpoint (I : Instance) (π : Order I) {t : ℕ} (ht : t ≤ I.n)
    (h : (stateAfter I π t).length = 3) : (3 : ℝ) / 2 < (stateAfter I π t).sum := by
  have hs := sum_load_at _ h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hs
  have h01 := pair_at I π ht (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have h02 := pair_at I π ht (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have h12 := pair_at I π ht (a := 1) (b := 2) (by omega) (by omega) (by decide)
  linarith only [hs, h01, h02, h12]

/-- The actual positions assigned to a stable bin index by a given time. -/
def receipts (I : Instance) (π : Order I) (t b : ℕ) : Finset (Fin I.n) :=
  (positions I t).filter (fun j => destAt I π j = b)

@[simp] theorem mem_receipts (I : Instance) (π : Order I) (t b : ℕ) (j : Fin I.n) :
    j ∈ receipts I π t b ↔ j.val < t ∧ destAt I π j = b := by simp [receipts, positions]

/-- Exact receipt volume, with no relabeling or extra tie assumptions. -/
theorem load_eq_receipts (I : Instance) (π : Order I) (b t : ℕ) (ht : t ≤ I.n) :
    load (stateAfter I π t) b = ∑ j ∈ receipts I π t b, I.size (π j) := by
  induction t with
  | zero => simp [stateAfter, runFrom, load, receipts, positions]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change load (stateAfter I π (j.val + 1)) b = ∑ i ∈ receipts I π (j.val + 1) b, I.size (π i)
    rw [stateAfter_succ, load_step, ih (by omega)]
    change (∑ i ∈ receipts I π t b, I.size (π i)) + (if b = destAt I π j then I.size (π j) else 0) = _
    simp only [receipts, positions_succ, Finset.filter_insert]
    by_cases hb : destAt I π j = b
    · have hn : j ∉ (positions I j.val).filter (fun i => destAt I π i = b) := by simp [positions]
      simp only [if_pos hb, if_pos hb.symm, Finset.sum_insert hn]
      exact add_comm _ _
    · simp [hb, Ne.symm hb, j]

/-- Positions before an opener cannot already have been assigned to its bin. -/
theorem receipt_after_open (I : Instance) (π : Order I) {x j : Fin I.n} {b : ℕ}
    (hx : Opens I π x b) (hj : destAt I π j = b) : x.val ≤ j.val := by
  by_contra! hl
  have hm := length_mono I π (show j.val + 1 ≤ x.val by omega) x.isLt.le
  have hh := destAt_lt I π j
  rw [hj] at hh
  rw [hx.1] at hm
  omega

/-- Round 17 first-refill obstruction for the actual third bin. -/
theorem third_stays_singleton (I : Instance) (π : Order I) (hv : volume I ≤ 3)
    {e x y : Fin I.n} (he : Opens I π e 2) (hx : Opens I π x 3) (hy : Opens I π y 4)
    (hpair : 1 < I.size (π x) + I.size (π y)) {a : ℕ} (ha : a < 2)
    (hheavy : I.size (π e) < load (stateAfter I π (e.val + 1)) a)
    {t : ℕ} (het : e.val + 1 ≤ t) (hty : t ≤ y.val) :
    load (stateAfter I π t) 2 = I.size (π e) := by
  let b := if a = 0 then 1 else 0
  have hxy := opens_order I π hx hy (by decide)
  have ht : y.val + 1 ≤ I.n := Nat.succ_le_of_lt y.isLt
  have hb : b < 2 := by dsimp [b]; split <;> omega
  have hne : b ≠ a := by dsimp [b]; split <;> omega
  have hbl := opens_refuses I π he hb
  have htya := opens_length I π hy
  have hsum := sum_load_at _ htya
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hsum
  have htotal := (prefix_total I π ht).trans hv
  have hfour := opens_load I π hx
  have hfour' := load_mono I π 3 (show x.val + 1 ≤ y.val + 1 by omega) ht
  have hfifth := opens_load I π hy
  have hlen := opens_length I π he
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hh : t = e.val
    · subst t
      exact opens_load I π he
    · have hle : e.val + 1 ≤ t := by omega
      have ht' : t ≤ I.n := by omega
      have hi := ih hle (by omega)
      let j : Fin I.n := ⟨t, by omega⟩
      change load (stateAfter I π (j.val + 1)) 2 = _
      rw [stateAfter_succ, load_step, hi]
      split
      · rename_i hd
        exfalso
        let s := stateAfter I π t
        let ai : Fin s.length := ⟨a, by
          have hl := length_mono I π hle ht'; change a < (stateAfter I π t).length; omega⟩
        have htarget : ∃ k : Fin s.length, k.val = 2 ∧ target s (I.size (π j)) = some k := by
          change 2 = ((target s (I.size (π j))).map Fin.val).getD s.length at hd
          cases hq : target s (I.size (π j)) with
          | none =>
            have hl := length_mono I π hle ht'
            simp [hq, s] at hd
            omega
          | some k => exact ⟨k, by simpa [hq] using hd.symm, rfl⟩
        obtain ⟨k, hk, htarget⟩ := htarget
        have hkload : s.get k = I.size (π e) := by
          rw [← load_eq _ k, hk]
          exact hi
        have haload := load_mono I π a hle ht'
        have har : 1 < load s a + I.size (π j) := by
          by_contra! hh
          rw [load_eq _ ai] at hh
          have hh' := (target_eq_some_iff _ _ k).mp htarget |>.2.1 ai hh
          rw [← load_eq _ ai, hkload] at hh'
          change load s a ≤ I.size (π e) at hh'
          linarith only [hh', haload, hheavy]
        have hm0 := load_mono I π a (show t ≤ y.val + 1 by omega) ht
        have hm1 := load_mono I π b (show e.val ≤ y.val + 1 by omega) ht
        have hm2 := load_mono I π 2 (show j.val + 1 ≤ y.val + 1 from by change t + 1 ≤ y.val + 1; omega) ht
        rw [stateAfter_succ, load_step, if_pos hd, hi] at hm2
        change load (stateAfter I π t) a + I.size (π j) > 1 at har
        have hp : 2 - I.size (π j) - I.size (π e) <
            load (stateAfter I π (y.val + 1)) 0 + load (stateAfter I π (y.val + 1)) 1 := by
          have hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by dsimp [b]; split <;> omega
          rcases hab with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            rw [h0] at har hm0 <;> rw [h1] at hbl hm1 <;> linarith only [har, hm0, hbl, hm1]
        linarith only [hsum, htotal, hp, hm2, hfour, hfour', hfifth, hpair]
      · exact add_zero _

end
end BFAbsolute.ThreeBins
