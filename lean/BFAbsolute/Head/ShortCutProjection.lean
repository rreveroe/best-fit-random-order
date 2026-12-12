import BFAbsolute.Head.ShortCutReady

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

private theorem core_segment_append (I : Instance) (π : Order I) (a b t : ℕ)
    (h : t + (a + b) ≤ I.n) :
    thirdCoreSegment I π (a + b) t h =
      thirdCoreSegment I π a t (by omega) ++ thirdCoreSegment I π b (t + a) (by omega) := by
  induction a generalizing t with
  | zero => simp [thirdCoreSegment]
  | succ a ih =>
    have hn : t + 1 + (a + b) ≤ I.n := by omega
    have hLen : thirdCoreSegment I π (a + 1 + b) t h =
        thirdCoreSegment I π ((a + b) + 1) t (by omega) :=
      congrArg (fun x : {n : ℕ // t + n ≤ I.n} => thirdCoreSegment I π x.val t x.property)
        (show (⟨a + 1 + b, h⟩ : {n : ℕ // t + n ≤ I.n}) = ⟨(a + b) + 1, by omega⟩ from
          Subtype.ext (show a + 1 + b = (a + b) + 1 by omega))
    rw [hLen, thirdCoreSegment, thirdCoreSegment]
    let i : Fin I.n := ⟨t, by omega⟩
    rw [ih (t + 1) hn]
    have hShift : thirdCoreSegment I π b (t + 1 + a) (by omega) =
        thirdCoreSegment I π b (t + (a + 1)) (by omega) :=
      congrArg (fun x : {t' : ℕ // t' + b ≤ I.n} => thirdCoreSegment I π b x.val x.property)
        (show (⟨t + 1 + a, by omega⟩ : {t' : ℕ // t' + b ≤ I.n}) = ⟨t + (a + 1), by omega⟩ from
          Subtype.ext (show t + 1 + a = t + (a + 1) by omega))
    rw [hShift]
    by_cases hsz : 1 / 3 < I.size (π i)
    · simp only [i, if_pos hsz, List.cons_append]
    · simp only [i, if_neg hsz]

private theorem core_segment_empty (I : Instance) (π : Order I) (a t : ℕ) (h : t + a ≤ I.n)
    (hd : ∀ i : Fin I.n, t ≤ i.val → i.val < t + a → I.size (π i) ≤ 1 / 3) :
    thirdCoreSegment I π a t h = [] := by
  induction a generalizing t with
  | zero => rfl
  | succ a ih =>
    rw [thirdCoreSegment]
    let i : Fin I.n := ⟨t, by omega⟩
    have hi := hd i le_rfl (by change t < _; omega)
    rw [if_neg (not_lt_of_ge hi)]
    exact ih (t + 1) (by omega) (fun j h₁ h₂ => hd j (by omega) (by omega))

private theorem core_segment_map_label (I : Instance) (π : Order I) (a t : ℕ) (h : t + a ≤ I.n) :
    (thirdCoreSegment I π a t h).map π =
      (List.ofFn (fun j : Fin a => π ⟨t + j.val, by have := j.isLt; omega⟩)).filter
        (fun x => decide (1 / 3 < I.size x)) := by
  classical
  induction a generalizing t with
  | zero => simp [thirdCoreSegment]
  | succ a ih =>
    let i : Fin I.n := ⟨t, by omega⟩
    have hTail : (fun j : Fin a => π ⟨t + (j.succ : ℕ), by have := j.isLt; omega⟩) =
        fun j : Fin a => π ⟨(t + 1) + (j : ℕ), by have := j.isLt; omega⟩ := by
      funext j
      congr 1
      exact Fin.ext (by simp; omega)
    rw [thirdCoreSegment, List.ofFn_succ, hTail]
    simp only [List.filter_cons]
    by_cases hc : 1 / 3 < I.size (π i)
    · simp only [i, Fin.val_zero, Nat.add_zero, decide_eq_true_eq, if_pos hc, List.map_cons, ih]
    · simp only [i, Fin.val_zero, Nat.add_zero, decide_eq_true_eq, if_neg hc, ih]

private theorem core_segment_whole (I : Instance) (π : Order I) :
    (thirdCoreSegment I π I.n 0 (by omega)).map π = project I (thirdStock I) π := by
  rw [core_segment_map_label]
  simp only [project, word, mem_thirdStock, Nat.zero_add]

/-- Short-cut event exactly in the historical coding, before its separate
finite count. The first medium is consumed by the old bin. -/
def ShortWaitEvent (k : ℕ) (w : List ℕ) : Prop :=
  ∃ a xs, w = a :: xs ∧ a < k ∧ NumericsFull.NoPairSuffix k none xs

theorem third_short_projected_event (I : Instance) (π : Order I) (A : FullThirdMatching I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (htop : (bins I π : ℝ) = totalPrice I (1 / 3) + 1) (hold : oldCount I π (1 / 3) = 1)
    (r : ℝ) (hr : 0 < r) (hpeak : maxPrefix I π (1 / 3) r ≤ r / 3) :
    ShortWaitEvent (opt I) ((project I (thirdStock I) π).map A.code) := by
  obtain ⟨j, ⟨hj, hj'⟩, hfirst, hlate, hsuf⟩ := third_short_noPairSuffix I π A hfull htop hold r hr hpeak
  let s := max (cutTime I π (1 / 3)) (j.val + 1)
  have hj_s : j.val + 1 ≤ s := le_max_right _ _
  have hs_n : s ≤ I.n := max_le (cutTime_le I π (1 / 3)) j.isLt
  have hEmpty0 : thirdCoreSegment I π j.val 0 (by have := j.isLt; omega) = [] :=
    core_segment_empty I π _ _ _ (fun i _ hi => hfirst i (by simpa using hi))
  have hFirst : thirdCoreSegment I π 1 j.val (by have := j.isLt; omega) = [j] := by
    rw [thirdCoreSegment, if_pos hj, thirdCoreSegment]
  have hEmpty1 : thirdCoreSegment I π (s - (j.val + 1)) (j.val + 1) (by omega) = [] :=
    core_segment_empty I π _ _ _ (fun i hi hu => le_of_not_gt fun hc => by
      have he : i ≠ j := by intro he; rw [he] at hi; omega
      have hh : s ≤ i.val := hlate i he hc
      omega)
  have hprefix : thirdCoreSegment I π s 0 (by omega) = [j] := by
    have hab := core_segment_append I π (j.val + 1) (s - (j.val + 1)) 0 (by omega)
    have hab₀ := core_segment_append I π j.val 1 0 (by have := j.isLt; omega)
    simpa only [Nat.add_sub_of_le hj_s, Nat.zero_add, hab₀, hEmpty0, hFirst, hEmpty1,
      List.nil_append, List.append_nil] using hab
  have hwhole : thirdCoreSegment I π I.n 0 (by omega) =
      j :: thirdCoreSegment I π (I.n - s) s (by omega) := by
    have hab := core_segment_append I π s (I.n - s) 0 (by omega)
    simpa only [Nat.add_sub_of_le hs_n, Nat.zero_add, hprefix, List.singleton_append] using hab
  refine ⟨A.code (π j), (thirdCoreSegment I π (I.n - s) s (by omega)).map (fun i => A.code (π i)),
    ?_, (A.code_medium _ hj).2 hj', hsuf⟩
  rw [← core_segment_whole I π, hwhole, List.map_cons, List.map_cons, List.map_map]
  rfl

end BFAbsolute.Head