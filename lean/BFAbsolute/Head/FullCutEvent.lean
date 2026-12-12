import BFAbsolute.Head.FullCutProjection
import BFAbsolute.Head.FullCore

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

noncomputable section

private theorem thirdCoreSegment_eq_filter_ofFn (I : Instance) (π : Order I) (len t : ℕ)
    (h : t + len ≤ I.n) :
    thirdCoreSegment I π len t h =
      (List.ofFn (fun j : Fin len => (⟨t + j.val, by have := j.isLt; omega⟩ : Fin I.n))).filter
        (fun j => decide (1 / 3 < I.size (π j))) := by
  induction len generalizing t with
  | zero => simp [thirdCoreSegment]
  | succ len ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    let f (i : Fin (len + 1)) : Fin I.n := ⟨t + i.val, by have := i.isLt; omega⟩
    let g (i : Fin len) : Fin I.n := ⟨t + 1 + i.val, by have := i.isLt; omega⟩
    have hf : (fun i : Fin len => f i.succ) = g := by
      funext i
      apply Fin.ext
      change t + (i.val + 1) = t + 1 + i.val
      omega
    change thirdCoreSegment I π (len + 1) t h =
      (List.ofFn f).filter (fun j => decide (1 / 3 < I.size (π j)))
    rw [List.ofFn_succ, hf]
    have hz : f 0 = j := by apply Fin.ext; simp [f, j]
    rw [hz, thirdCoreSegment, ih (t + 1) (by omega), List.filter_cons]
    simp [j, g]

/-- The core segment retains exactly the positions in its original clock
interval; its definition reads them in increasing arrival order. -/
theorem mem_thirdCoreSegment (I : Instance) (π : Order I) (len t : ℕ) (h : t + len ≤ I.n)
    (j : Fin I.n) : j ∈ thirdCoreSegment I π len t h ↔
      t ≤ j.val ∧ j.val < t + len ∧ 1 / 3 < I.size (π j) := by
  rw [thirdCoreSegment_eq_filter_ofFn, List.mem_filter, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi⟩, hc⟩
    have hj : t + i.val = j.val := congrArg Fin.val hi
    exact ⟨by omega, by have := i.isLt; omega, hc⟩
  · rintro ⟨ht, hl, hc⟩
    refine ⟨⟨⟨j.val - t, by omega⟩, Fin.ext ?_⟩, hc⟩
    change t + (j.val - t) = j.val
    omega

private theorem thirdCoreSegment_nodup (I : Instance) (π : Order I) (len t : ℕ) (h : t + len ≤ I.n) :
    (thirdCoreSegment I π len t h).Nodup := by
  rw [thirdCoreSegment_eq_filter_ofFn]
  apply List.Nodup.filter
  apply List.nodup_ofFn_ofInjective
  intro i j he
  apply Fin.ext
  have hh : t + i.val = t + j.val := congrArg Fin.val he
  omega

private theorem thirdCoreSegment_congr (I : Instance) (π : Order I) {m n t u : ℕ}
    (hlen : m = n) (hstart : t = u) (ht : t + m ≤ I.n) (hu : u + n ≤ I.n) :
    thirdCoreSegment I π m t ht = thirdCoreSegment I π n u hu := by
  subst n
  subst u
  rfl

/-- Adjacent original-clock core projections concatenate without reordering. -/
theorem thirdCoreSegment_append (I : Instance) (π : Order I) (u v t : ℕ) (h : t + (u + v) ≤ I.n) :
    thirdCoreSegment I π (u + v) t h = thirdCoreSegment I π u t (by omega) ++
      thirdCoreSegment I π v (t + u) (by omega) := by
  induction u generalizing t with
  | zero => simp [thirdCoreSegment]
  | succ u ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    have hn : (t + 1) + (u + v) ≤ I.n := by omega
    have hi := ih (t + 1) hn
    have he : thirdCoreSegment I π (u + 1 + v) t h =
        thirdCoreSegment I π (u + v + 1) t (by omega) :=
      thirdCoreSegment_congr I π (by omega) rfl _ _
    have he' : thirdCoreSegment I π v (t + 1 + u) (by omega) =
        thirdCoreSegment I π v (t + (u + 1)) (by omega) :=
      thirdCoreSegment_congr I π rfl (by omega) _ _
    rw [he]
    simp only [thirdCoreSegment]
    rw [hi, he']
    change (if 1 / 3 < I.size (π j) then j :: _ else _) =
      (if 1 / 3 < I.size (π j) then j :: _ else _) ++ _
    by_cases hc : 1 / 3 < I.size (π j)
    · simp only [if_pos hc, List.cons_append]
    · simp only [if_neg hc]

/-- The full core clock segment agrees with the fixed-stock projection used
by the uniform labelled law. -/
theorem project_thirdStock_eq_segment (I : Instance) (π : Order I) :
    project I (thirdStock I) π = (thirdCoreSegment I π I.n 0 (by omega)).map π := by
  rw [project, word, thirdCoreSegment_eq_filter_ofFn]
  have hz : (fun j : Fin I.n => (⟨0 + j.val, by have := j.isLt; omega⟩ : Fin I.n)) = id := by
    funext j
    apply Fin.ext
    exact Nat.zero_add _
  rw [hz]
  have he : (List.ofFn fun j => π j) = (List.ofFn (id : Fin I.n → Fin I.n)).map π := by
    rw [List.map_ofFn]; rfl
  rw [he, List.filter_map]
  apply congrArg (List.map π)
  have hpred : ((fun i => decide (i ∈ thirdStock I)) ∘ π) =
      (fun j => decide (1 / 3 < I.size (π j))) := by
    funext j
    simp [mem_thirdStock]
  rw [hpred]

private theorem thirdPrefix_filter_length (I : Instance) (π : Order I) (t : ℕ) (ht : t ≤ I.n)
    (p : Fin I.n → Bool) :
    ((thirdCoreSegment I π t 0 (by omega)).filter p).length =
      ((positions I t).filter (fun j => 1 / 3 < I.size (π j) ∧ p j)).card := by
  rw [← List.toFinset_card_of_nodup ((thirdCoreSegment_nodup I π t 0 (by omega)).filter p)]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, mem_positions, mem_thirdCoreSegment,
    Nat.zero_le, Nat.zero_add, true_and, and_assoc]

private theorem e2_of_prefix_counts (k : ℕ) (p q : List ℕ)
    (hp : (p.length = 2 ∧ (p.filter (fun x => decide (x < k))).length = 1) ∨
      (p.length = 3 ∧ (p.filter (fun x => decide (x < k))).length = 3))
    (hq : NumericsFull.NoPairSuffix k none q) : NumericsFull.E2 k (p ++ q) := by
  rcases hp with ⟨hl, hm⟩ | ⟨hl, hm⟩
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
    apply Or.inl
    refine ⟨x, y, q, rfl, ?_, hq⟩
    by_cases hx : x < k <;> by_cases hy : y < k
    · simp [hx, hy] at hm
    · exact Or.inl ⟨hx, Nat.le_of_not_gt hy⟩
    · exact Or.inr ⟨Nat.le_of_not_gt hx, hy⟩
    · simp [hx, hy] at hm
  · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
    have hall : ∀ a ∈ [x, y, z], a < k := by
      simpa only [decide_eq_true_eq] using
        (List.length_filter_eq_length_iff.mp (show (([x, y, z] : List ℕ).filter
          (fun x => decide (x < k))).length = [x, y, z].length from hm))
    exact Or.inr ⟨x, y, z, q, rfl, hall x (by simp), hall y (by simp), hall z (by simp), hq⟩

/-- In the E2 low-peak residue the complete, fixed-stock ranked word passes
the frozen E2 event: its actual cut prefix is LM/ML or MMM and the remaining
core word passes the historical no-pair suffix scan. -/
theorem full_third_E2_projected_event {I : Instance} {π : Order I}
    (A : FullThirdMatching I) (h : ThirdE2Cut I π) :
    NumericsFull.E2 (opt I) ((project I (thirdStock I) π).map A.code) := by
  classical
  let t := cutTime I π (1 / 3)
  have ht : t ≤ I.n := cutTime_le I π (1 / 3)
  let s := thirdCoreSegment I π t 0 (by omega)
  let r := thirdCoreSegment I π (I.n - t) t (by omega)
  let code (j : Fin I.n) := A.code (π j)
  let p := s.map code
  let q := r.map code
  have hword : ((project I (thirdStock I) π).map A.code) = p ++ q := by
    rw [project_thirdStock_eq_segment, List.map_map]
    change (thirdCoreSegment I π I.n 0 _).map code = _
    have hseg := thirdCoreSegment_append I π t (I.n - t) 0 (by omega)
    have he : thirdCoreSegment I π I.n 0 (by omega) =
        thirdCoreSegment I π (t + (I.n - t)) 0 (by omega) :=
      thirdCoreSegment_congr I π (by omega) rfl _ _
    simp only [Nat.zero_add] at hseg
    rw [he, hseg, List.map_append]
  have hq : NumericsFull.NoPairSuffix (opt I) none q :=
    third_E2_noPairSuffix h (opt I) code (fun j => A.code_medium (π j))
      (fun w j => A.code_fit (π w) (π j))
  let S := positions I t
  let L := thirdLargePositions I π S
  let M := thirdMediumPositions I π S
  have hdisj : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro j hl hm
    exact (not_lt_of_ge (Finset.mem_filter.mp hm).2.2) (Finset.mem_filter.mp hl).2
  have hlength : p.length = L.card + M.card := by
    have hs := thirdPrefix_filter_length I π t ht (fun _ => true)
    simp only [List.filter_true, and_true] at hs
    rw [third_core_positions_eq_union, Finset.card_union_of_disjoint hdisj] at hs
    simpa only [p, List.length_map] using hs
  have hmed : (p.filter (fun x => decide (x < opt I))).length = M.card := by
    rw [show p = s.map code from rfl, List.filter_map, List.length_map]
    have hs := thirdPrefix_filter_length I π t ht (fun j => decide (code j < opt I))
    rw [show (fun x => decide (x < opt I)) ∘ code = (fun j => decide (code j < opt I)) from rfl]
    rw [hs]
    congr 1
    ext j
    simp only [M, thirdMediumPositions, Finset.mem_filter, decide_eq_true_eq]
    exact and_congr_right fun _ => and_congr_right fun hcore => A.code_medium (π j) hcore
  rw [hword]
  apply e2_of_prefix_counts (opt I) p q _ hq
  rcases full_third_E2_prefix_types I π h.prefixPrice_eq with ⟨hL, hM⟩ | ⟨hL, hM⟩
  · exact Or.inl ⟨by rw [hlength, hL, hM], by rw [hmed, hM]⟩
  · exact Or.inr ⟨by rw [hlength, hL, hM], by rw [hmed, hM]⟩

/-- Specialized pointwise inclusion with only the actual low-peak hypotheses. -/
theorem full_third_six_low_peak_E2_event {I : Instance} {π : Order I} (A : FullThirdMatching I)
    (hfull : totalPrice I (1 / 3) = 9) (hopt : opt I = 6) (hB : bins I π = 10)
    (hmany : 2 ≤ oldCount I π (1 / 3)) (hlo : maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3) :
    NumericsFull.E2 6 ((project I (thirdStock I) π).map A.code) := by
  rw [← hopt]
  exact full_third_E2_projected_event A (thirdE2Cut_of_low_peak I π hfull hopt hB hmany hlo)

end

end BFAbsolute.Head
