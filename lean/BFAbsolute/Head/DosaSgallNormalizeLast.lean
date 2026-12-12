import BFAbsolute.Head.DosaSgallNormalize

/-! Appendix C, Lemma 4.1(v). Delete the last arrival fitting an already
finished bin. Its actual destination is an old bin with enough preload to
reject the whole suffix even without the deleted receipt. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

/-- The ordered states differ only at the rank of the omitted receipt.
The first state includes the receipt; the second has not packed it. -/
private def LastReplay (s t : State) (r : ℕ) (d : ℝ) : Prop :=
  s.length = t.length ∧ (∀ b, b ≠ r → load s b = load t b) ∧ load s r = load t r + d

private theorem LastReplay.step {s t : State} {r : ℕ} {d x : ℝ}
    (h : LastReplay s t r d) (hd : 0 ≤ d) (href : 1 < load t r + x) :
    targetIndex s x = targetIndex t x ∧ LastReplay (BFShared.step s x) (BFShared.step t x) r d := by
  obtain ⟨hl, he, hr⟩ := h
  have href' : 1 < load s r + x := by linarith
  let f (i : Fin s.length) : Fin t.length := ⟨i.val, hl ▸ i.isLt⟩
  let g (j : Fin t.length) : Fin s.length := ⟨j.val, hl.symm ▸ j.isLt⟩
  have e (j : Fin t.length) (hj : j.val ≠ r) : s.get (g j) = t.get j := by
    rw [← load_eq_get, ← load_eq_get]
    exact he j.val hj
  have htfit (j : Fin t.length) (hj : t.get j + x ≤ 1) : j.val ≠ r := by
    rw [← load_eq_get] at hj
    intro h; rw [h] at hj; linarith
  have transport : (target s x).map f = target t x := by
    cases hs : target s x with
    | none =>
      simp only [Option.map_none]
      symm
      apply (target_eq_none_iff _ _).mpr
      intro j
      by_cases hj : j.val = r
      · rwa [← load_eq_get, hj]
      · rw [← e j hj]
        exact (target_eq_none_iff _ _).mp hs (g j)
    | some i =>
      obtain ⟨hfit, hmax, hfirst⟩ := (target_eq_some_iff _ _ _).mp hs
      have hi : i.val ≠ r := by
        rw [← load_eq_get] at hfit
        intro h; rw [h] at hfit; linarith
      have ei : s.get i = t.get (f i) := e (f i) hi
      simp only [Option.map_some]
      symm
      apply (target_eq_some_iff _ _ _).mpr
      refine ⟨ei ▸ hfit, ?_, ?_⟩
      · intro j hj
        rw [← ei, ← e j (htfit j hj)]
        rw [← e j (htfit j hj)] at hj
        exact hmax (g j) hj
      · intro j hj hj'
        rw [← ei, ← e j (htfit j hj)] at hj'
        rw [← e j (htfit j hj)] at hj
        exact hfirst (g j) hj hj'
  have hidx : targetIndex s x = targetIndex t x := by
    cases hs : target s x with
    | none => simp [targetIndex, hs, ← transport, hl]
    | some i => simp [targetIndex, hs, ← transport, f]
  refine ⟨hidx, ?_, ?_, ?_⟩
  · cases hs : target s x <;> simp [BFShared.step, hs, ← transport, hl]
  · intro b hb
    rw [load_step, load_step, he b hb]
    change _ + (if b = targetIndex s x then x else 0) =
      _ + (if b = targetIndex t x then x else 0)
    rw [hidx]
  · rw [load_step, load_step]
    change load s r + (if r = targetIndex s x then x else 0) =
      load t r + (if r = targetIndex t x then x else 0) + d
    rw [hidx, hr]
    ac_rfl

/-- The source's finished-bin hypothesis, on the actual trace. -/
def FinalReceipt (I : Instance) (π : Order I) (b : Fin (bins I π)) (j : Fin I.n) : Prop :=
  destAt I π j = b.val ∧ ∀ l : Fin I.n, j < l → destAt I π l ≠ b.val

/-- The strict refusal statement (v) of Lemma 4.1. -/
def LaterRefusal (I : Instance) (π : Order I) : Prop :=
  ∀ (b : Fin (bins I π)) (j : Fin I.n), FinalReceipt I π b j →
    ∀ k : Fin I.n, j < k → 1 < bfLoad I π b + I.size (π k)

private theorem load_finished (I : Instance) (π : Order I) (b : Fin (bins I π))
    (j : Fin I.n) (hj : FinalReceipt I π b j) (t : ℕ) (hjt : j.val < t) (ht : t ≤ I.n) :
    load (stateAfter I π t) b.val = bfLoad I π b := by
  change _ = load (stateAfter I π I.n) b.val
  rw [load_eq_sum_receipts I π _ t ht, load_eq_sum_receipts I π _ _ le_rfl]
  congr 1
  ext l
  simp only [mem_receipts, l.isLt, true_and]
  refine ⟨And.right, fun hd => ⟨?_, hd⟩⟩
  by_contra! hl
  exact hj.2 l (show j.val < l.val from lt_of_lt_of_le hjt hl) hd.symm

private theorem targetIndex_ne_of_refusal {s : State} {x : ℝ} {r : ℕ}
    (hr : r < s.length) (hf : 1 < load s r + x) : targetIndex s x ≠ r := by
  cases h : target s x with
  | none => simpa [targetIndex, h] using hr.ne'
  | some i =>
    intro he
    have hi : i.val = r := by simpa [targetIndex, h] using he
    have hf' := (target_eq_some_iff _ _ _).mp h |>.1
    rw [← load_eq_get, hi] at hf'
    linarith

/-- Run an original-clock prefix, omitting the receipt at clock k. -/
noncomputable def skipReceiptState (I : Instance) (π : Order I) (k : Fin I.n) (t : ℕ) : State :=
  runFrom [] ((((word I π).take t).eraseIdx k.val).map I.size)

private theorem skip_at (I : Instance) (π : Order I) (k : Fin I.n) :
    skipReceiptState I π k (k.val + 1) = stateAfter I π k.val := by
  have hk : k.val < (word I π).length := by simp [word]
  have ht : ((word I π).take k.val).length = k.val := by simp [word]
  unfold skipReceiptState stateAfter
  rw [List.take_succ_eq_append_getElem hk, List.eraseIdx_append_of_length_le ht.le]
  simp [ht]

private theorem skip_succ (I : Instance) (π : Order I) (k l : Fin I.n) (hkl : k < l) :
    skipReceiptState I π k (l.val + 1) = step (skipReceiptState I π k l.val) (I.size (π l)) := by
  have hl : l.val < (word I π).length := by simp [word]
  have ht : ((word I π).take l.val).length = l.val := by simp [word]
  have he : (word I π)[l.val] = π l := by simp [word, List.getElem_ofFn]
  unfold skipReceiptState
  rw [List.take_succ_eq_append_getElem hl, List.eraseIdx_append_of_lt_length (ht.symm ▸ hkl),
    he, List.map_append, runFrom_append]
  rfl

private theorem skip_replay (I : Instance) (π : Order I) (k : Fin I.n)
    (hOld : destAt I π k < (stateAfter I π k.val).length)
    (hSuffix : ∀ l : Fin I.n, k < l → 1 < preLoad I π k + I.size (π l)) :
    ∀ t, k.val < t → t ≤ I.n →
      LastReplay (stateAfter I π t) (skipReceiptState I π k t) (destAt I π k) (I.size (π k)) ∧
      load (skipReceiptState I π k t) (destAt I π k) = preLoad I π k := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro hkt ht
    by_cases he : t = k.val
    · subst t
      rw [skip_at]
      refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
      · rw [stateAfter_succ]
        have hne : target (stateAfter I π k.val) (I.size (π k)) ≠ none := by
          intro hn
          simp [destAt, hn] at hOld
        cases hs : target (stateAfter I π k.val) (I.size (π k)) with
        | none => exact (hne hs).elim
        | some i => simp [step, hs]
      · intro b hb
        rw [load_succ, if_neg hb, add_zero]
      · rw [load_succ, if_pos rfl]
    · let l : Fin I.n := ⟨t, by omega⟩
      have hkl : k < l := show k.val < t by omega
      obtain ⟨hrel, hload⟩ := ih hkl (by omega)
      have href : 1 < load (skipReceiptState I π k t) (destAt I π k) + I.size (π l) :=
        hload.symm ▸ hSuffix l hkl
      have hr : destAt I π k < (skipReceiptState I π k t).length := by
        rw [← hrel.1]
        exact hOld.trans_le (length_mono_between I π hkl.le (by omega))
      obtain ⟨_, hrel'⟩ := hrel.step (I.size_pos (π k)).le href
      change LastReplay (stateAfter I π (l.val + 1)) (skipReceiptState I π k (l.val + 1)) _ _ ∧ _
      rw [stateAfter_succ, skip_succ I π k l hkl]
      refine ⟨hrel', ?_⟩
      rw [load_step]
      change _ + (if destAt I π k = targetIndex (skipReceiptState I π k t) (I.size (π l))
        then _ else _) = _
      rw [if_neg (targetIndex_ne_of_refusal hr href).symm, add_zero, hload]

/-- Delete exactly the latest item fitting the finished bin. The final state
has the same rank count and other loads; every later arrival keeps its old
rank, including when the maximizer is chosen by a tie. -/
theorem skip_latest_fit_trace (I : Instance) (π : Order I)
    (b : Fin (bins I π)) (j k : Fin I.n) (hj : FinalReceipt I π b j)
    (hjk : j < k) (hfit : bfLoad I π b + I.size (π k) ≤ 1)
    (hlast : ∀ l : Fin I.n, k < l → 1 < bfLoad I π b + I.size (π l)) :
    (skipReceiptState I π k I.n).length = bins I π ∧
    (∀ r, r ≠ destAt I π k → load (skipReceiptState I π k I.n) r = load (stateAfter I π I.n) r) ∧
    load (stateAfter I π I.n) (destAt I π k) =
      load (skipReceiptState I π k I.n) (destAt I π k) + I.size (π k) ∧
    (∀ l : Fin I.n, k < l → targetIndex (skipReceiptState I π k l.val) (I.size (π l)) = destAt I π l) := by
  let s := stateAfter I π k.val
  have hb : b.val < s.length := by
    have h0 : b.val < (stateAfter I π (j.val + 1)).length := hj.1 ▸ destAt_lt I π j
    exact h0.trans_le (length_mono_between I π (by exact hjk) k.isLt.le)
  have he := load_finished I π b j hj k.val hjk k.isLt.le
  have hf : s.get ⟨b.val, hb⟩ + I.size (π k) ≤ 1 := by
    rw [← load_eq_get, he]
    exact hfit
  have hold : destAt I π k < s.length := by
    cases ht : target s (I.size (π k)) with
    | none => exact ((not_lt_of_ge hf) ((target_eq_none_iff _ _).mp ht ⟨b.val, hb⟩)).elim
    | some i =>
      change targetIndex s (I.size (π k)) < s.length
      simp [targetIndex, ht]
  have hpre : bfLoad I π b ≤ preLoad I π k := by
    cases ht : target s (I.size (π k)) with
    | none => exact ((not_lt_of_ge hf) ((target_eq_none_iff _ _).mp ht ⟨b.val, hb⟩)).elim
    | some i =>
      have hi := ((target_eq_some_iff _ _ _).mp ht).2.1 ⟨b.val, hb⟩ hf
      rw [← load_eq_get s ⟨b.val, hb⟩, ← load_eq_get s i, he] at hi
      simpa [preLoad, destAt, s, show target (stateAfter I π k.val) (I.size (π k)) = some i from ht] using hi
  have hsuf (l : Fin I.n) (hkl : k < l) : 1 < preLoad I π k + I.size (π l) :=
    (hlast l hkl).trans_le (add_le_add_right hpre _)
  have replay := skip_replay I π k hold hsuf
  obtain ⟨⟨hlen, hrest, hr⟩, _⟩ := replay I.n k.isLt le_rfl
  refine ⟨hlen.symm, fun r hn => (hrest r hn).symm, hr, ?_⟩
  intro l hkl
  obtain ⟨hrel, hload⟩ := replay l.val hkl l.isLt.le
  exact ((hrel.step (I.size_pos (π k)).le (hload.symm ▸ hsuf l hkl)).1).symm

private theorem bins_subword (I : Instance) (w : List (Label I)) (hw : 0 < w.length) :
    bins (subwordInstance I w hw) (Equiv.refl _) = (runFrom [] (w.map I.size)).length := by
  let u := List.ofFn (fun j : Fin w.length => j)
  have ht : u.take w.length = u := List.take_of_length_le (by simp [u])
  have hu : u.map w.get = w := by
    simpa only [u, List.map_ofFn, Function.comp_def] using List.ofFn_get w
  change (runFrom [] ((u.take w.length).map (fun j => I.size (w.get j)))).length = _
  rw [ht]
  calc
    _ = (runFrom [] ((u.map w.get).map I.size)).length := by
      simp only [List.map_map, Function.comp_def]
    _ = _ := by rw [hu]

/-- Appendix C (v): a failed strict refusal yields a genuine rational
violation on the word with one item deleted. The chosen OPT assignment
restricts, hence true OPT cannot increase. The item-count decrease is exact. -/
theorem normalize_later_fit (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (b : Fin (bins I π)) (j k₀ : Fin I.n) (hj : FinalReceipt I π b j)
    (hjk₀ : j < k₀) (hf₀ : bfLoad I π b + I.size (π k₀) ≤ 1) :
    ∃ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) ∧
      bins J σ = bins I π ∧ Feasible J (opt I) ∧ opt J ≤ opt I ∧ J.n + 1 = I.n ∧
      ¬ bins J σ ≤ (17 * opt J) / 10 := by
  classical
  let S := Finset.univ.filter (fun l : Fin I.n => j < l ∧ bfLoad I π b + I.size (π l) ≤ 1)
  have hS (l : Fin I.n) : l ∈ S ↔ j < l ∧ bfLoad I π b + I.size (π l) ≤ 1 := by simp [S]
  let hs : S.Nonempty := ⟨k₀, (hS k₀).mpr ⟨hjk₀, hf₀⟩⟩
  let k := S.max' hs
  obtain ⟨hjk, hf⟩ := (hS k).mp (Finset.max'_mem S hs)
  have hlast (l : Fin I.n) (hkl : k < l) : 1 < bfLoad I π b + I.size (π l) := by
    apply lt_of_not_ge
    intro hfl
    exact (not_le_of_gt hkl) (Finset.le_max' S l ((hS l).mpr ⟨hjk.trans hkl, hfl⟩))
  let w := (word I π).eraseIdx k.val
  have hwlen : w.length + 1 = I.n := by
    simp only [w, List.length_eraseIdx, word, List.length_ofFn, if_pos k.isLt]
    have := k.isLt
    omega
  have hw : 0 < w.length := by
    have ha : j.val < k.val := hjk
    have hb := k.isLt
    omega
  let J := subwordInstance I w hw
  let σ : Order J := Equiv.refl _
  have hnd : w.Nodup := (List.nodup_ofFn_ofInjective π.injective).sublist (List.eraseIdx_sublist _ _)
  have hb : bins J σ = bins I π := by
    rw [bins_subword I w hw]
    have ht : (word I π).take I.n = word I π := List.take_of_length_le (by simp [word])
    simpa only [skipReceiptState, ht, w] using (skip_latest_fit_trace I π b j k hj hjk hf hlast).1
  obtain ⟨p, hp⟩ := (opt_spec I).2.1
  have hfeas : Feasible J (opt I) := feasible_subwordInstance I w hw hnd p hp
  have ho : opt J ≤ opt I := (opt_spec J).2.2 _ hfeas
  refine ⟨J, σ, fun a => hrat (w.get a), hb, hfeas, ho, hwlen, ?_⟩
  intro hc
  exact hbad (hb ▸ hc.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 ho)))

/-- In the source's four-component lexicographic measure the decrease is in
component one, for any values of the three actual violation counts. -/
theorem normalization_measure_lt_of_one_deleted {n n' : ℕ} (hn : n' + 1 = n)
    (i j k i' j' k' : ℕ) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (n', i', j', k') (n, i, j, k) :=
  Prod.Lex.left _ _ (by omega)

/-- Any violation minimal in item count already satisfies condition (v).
The other components of the Appendix C measure need not be minimal. -/
theorem minimal_violation_later_refusal (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hmin : ∀ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) →
      (¬ bins J σ ≤ (17 * opt J) / 10) → I.n ≤ J.n) : LaterRefusal I π := by
  intro b j hj k hjk
  apply lt_of_not_ge
  intro hf
  obtain ⟨J, σ, hr, _, _, _, hn, hJbad⟩ := normalize_later_fit I π hrat hbad b j k hj hjk hf
  have := hmin J σ hr hJbad
  omega

/-- The level consequence of (v): the pre-load of an actual later placement
is strictly less than the finished load, including when a new bin opens. -/
theorem later_preLoad_lt_of_later_refusal (I : Instance) (π : Order I)
    (hn : LaterRefusal I π) (b : Fin (bins I π)) (j k : Fin I.n)
    (hj : FinalReceipt I π b j) (hjk : j < k) : preLoad I π k < bfLoad I π b := by
  let s := stateAfter I π k.val
  let x := I.size (π k)
  have hd : preLoad I π k = load s (targetIndex s x) := rfl
  have hfit : preLoad I π k + x ≤ 1 := by
    rw [hd]
    cases h : target s x with
    | none =>
      simp only [targetIndex, h, Option.map_none, Option.getD_none, load_eq_zero_of_ge s le_rfl, zero_add]
      exact I.size_le_one _
    | some i =>
      simpa [targetIndex, h, load_eq_get s i] using ((target_eq_some_iff s x i).mp h).1
  have href := hn b j hj k hjk
  change 1 < bfLoad I π b + x at href
  linarith

/-- The same minimum-item rational violation satisfies both strict-deletion
conditions. This does not assert the remaining Appendix C conditions. -/
theorem exists_violation_normalized_ii_v
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      (¬ bins I π ≤ (17 * opt I) / 10) ∧ RefusedReceiptSingleton I π ∧ LaterRefusal I π := by
  classical
  let P (n : ℕ) := ∃ (I : Instance) (π : Order I), I.n = n ∧
    (∀ a, ∃ q : ℚ, I.size a = q) ∧ ¬ bins I π ≤ (17 * opt I) / 10
  have hp : ∃ n, P n := by
    obtain ⟨I, π, hr, hb⟩ := hex
    exact ⟨I.n, I, π, rfl, hr, hb⟩
  obtain ⟨I, π, hn, hr, hb⟩ := Nat.find_spec hp
  have hmin (J : Instance) (σ : Order J) (hJr : ∀ a, ∃ q : ℚ, J.size a = q)
      (hJb : ¬ bins J σ ≤ (17 * opt J) / 10) : I.n ≤ J.n :=
    hn.le.trans (Nat.find_min' hp (show P J.n from ⟨J, σ, rfl, hJr, hJb⟩))
  exact ⟨I, π, hr, hb, minimal_violation_refused_receipt_singleton I π hr hb hmin,
    minimal_violation_later_refusal I π hr hb hmin⟩

end BFAbsolute.DosaSgall
