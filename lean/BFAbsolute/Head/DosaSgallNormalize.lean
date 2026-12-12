import BFAbsolute.Head.DosaSgallReplay
import BFAbsolute.Head.DosaSgallBFWeight
import Mathlib.Data.List.Nodup

/-! Appendix C, Lemma 4.1(ii): remove a nonsingleton BF fiber except for a
receipt refused by all other final bins, then replay it as the last arrival. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- Package a nonempty ordered subword, keeping its sizes and giving each
occurrence a new label in its new arrival order. -/
def subwordInstance (I : Instance) (w : List (Label I)) (hw : 0 < w.length) : Instance where
  n := w.length
  n_pos := hw
  size := fun j => I.size (w.get j)
  size_pos := fun j => I.size_pos (w.get j)
  size_le_one := fun j => I.size_le_one (w.get j)

private theorem bins_subwordInstance (I : Instance) (w : List (Label I)) (hw : 0 < w.length) :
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

/-- A feasible assignment restricts to any nonempty duplicate-free subword.
The witness uses the same rows, so the comparison is on the true `opt`. -/
theorem feasible_subwordInstance (I : Instance) (w : List (Label I)) (hw : 0 < w.length)
    (hnd : w.Nodup) {k : ℕ} (p : Label I → Fin k) (hp : ∀ m, rowLoad I p m ≤ 1) :
    Feasible (subwordInstance I w hw) k := by
  classical
  let e : Fin w.length ↪ Label I := ⟨w.get, List.nodup_iff_injective_get.mp hnd⟩
  refine ⟨fun a => p (e a), fun m => ?_⟩
  let T : Finset (Fin w.length) := Finset.univ.filter fun a => p (e a) = m
  let U : Finset (Label I) := Finset.univ.filter fun a => p a = m
  have hsub : T.map e ⊆ U := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub (fun a _ _ => (I.size_pos a).le)
  rw [Finset.sum_map] at h
  exact h.trans (hp m)

/-- An equivalent description of the replay word directly as a filter of
original labels. It is a filter by the completed trace, not a BF rerun. -/
theorem eraseFinalFiberWord_eq_filter (I : Instance) (π : Order I) (r : Fin (bins I π)) :
    eraseFinalFiberWord I π r =
      (word I π).filter (fun a => decide (destAt I π (π.symm a) ≠ r.val)) := by
  have ht : List.ofFn (fun j => (π j, destAt I π j)) =
      (word I π).map (fun a => (a, destAt I π (π.symm a))) := by
    simp [word, List.map_ofFn, Function.comp_def]
  rw [eraseFinalFiberWord, survivingWord, ht, List.filterMap_map, ← List.filterMap_eq_filter]
  congr 1
  funext a
  by_cases h : destAt I π (π.symm a) = r.val <;> simp [Option.guard, h]

@[simp] theorem mem_eraseFinalFiberWord (I : Instance) (π : Order I) (r : Fin (bins I π)) (a : Label I) :
    a ∈ eraseFinalFiberWord I π r ↔ destAt I π (π.symm a) ≠ r.val := by
  have ha : a ∈ word I π := List.mem_ofFn.mpr ⟨π.symm a, π.apply_symm_apply a⟩
  simp [eraseFinalFiberWord_eq_filter, ha]

/-- The exact Appendix C (ii) word: replay the other fibers, then retain one
label of the deleted fiber as the final arrival. -/
noncomputable def dropFiberKeepLast (I : Instance) (π : Order I) (r : Fin (bins I π))
    (j : Fin I.n) : List (Label I) := eraseFinalFiberWord I π r ++ [π j]

private theorem dropFiberKeepLast_pos (I : Instance) (π : Order I) (r : Fin (bins I π)) (j : Fin I.n) :
    0 < (dropFiberKeepLast I π r j).length := by simp [dropFiberKeepLast]

theorem dropFiberKeepLast_nodup (I : Instance) (π : Order I) (r : Fin (bins I π))
    (j : Fin I.n) (hj : destAt I π j = r.val) : (dropFiberKeepLast I π r j).Nodup := by
  have hn : (word I π).Nodup := List.nodup_ofFn_ofInjective π.injective
  have he : (eraseFinalFiberWord I π r).Nodup := by
    rw [eraseFinalFiberWord_eq_filter]
    exact hn.filter _
  have hjnot : π j ∉ eraseFinalFiberWord I π r := by simp [hj]
  apply he.append (by simp)
  intro a ha hb
  simp only [List.mem_singleton] at hb
  exact hjnot (hb ▸ ha)

theorem dropFiberKeepLast_shorter (I : Instance) (π : Order I) (r : Fin (bins I π))
    (j k : Fin I.n) (hj : destAt I π j = r.val) (hk : destAt I π k = r.val) (hjk : j ≠ k) :
    (dropFiberKeepLast I π r j).length < I.n := by
  classical
  let w := dropFiberKeepLast I π r j
  have hne : π k ∉ w := by
    have he : π k ≠ π j := fun he => hjk (π.injective he).symm
    simp [w, dropFiberKeepLast, hk, he]
  have hproper : w.toFinset ⊂ (Finset.univ : Finset (Label I)) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun he => hne ?_⟩
    exact List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ (π k))
  have he : w.toFinset.card = w.length := List.toFinset_card_of_nodup (dropFiberKeepLast_nodup I π r j hj)
  have hlt := Finset.card_lt_card hproper
  rw [he] at hlt
  simpa using hlt

/-- The saved item opens the last bin, restoring exactly the original count.
The load before appending it is the replayed state with its original bin erased. -/
theorem dropFiberKeepLast_count (I : Instance) (π : Order I) (r : Fin (bins I π)) (j : Fin I.n)
    (href : ∀ b : Fin (bins I π), b ≠ r → 1 < bfLoad I π b + I.size (π j)) :
    (runFrom [] ((dropFiberKeepLast I π r j).map I.size)).length = bins I π := by
  have ht : target ((stateAfter I π I.n).eraseIdx r.val) (I.size (π j)) = none := by
    apply target_none_eraseIdx_of_survivor_refusal
    intro b hb
    have h := href b (fun h => hb (congrArg Fin.val h))
    change 1 < load (stateAfter I π I.n) b.val + I.size (π j) at h
    rwa [load_eq_get] at h
  have hr : r.val < (stateAfter I π I.n).length := r.isLt
  rw [dropFiberKeepLast, List.map_append, runFrom_append, (replay_after_erase_finalFiber I π r).1]
  change (step ((stateAfter I π I.n).eraseIdx r.val) (I.size (π j))).length = bins I π
  rw [step, ht, List.length_append, List.length_eraseIdx, if_pos hr]
  change _ - 1 + 1 = _
  have hlen : (stateAfter I π I.n).length = bins I π := rfl
  omega

/-- Appendix C, Lemma 4.1(ii): on a rational violation the replacement has
the same actual BF count and a feasible restriction of the original optimal
assignment, while the first lexicographic component strictly decreases. -/
theorem normalize_refused_receipt (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (r : Fin (bins I π)) (j k : Fin I.n) (hj : destAt I π j = r.val)
    (hk : destAt I π k = r.val) (hjk : j ≠ k)
    (href : ∀ b : Fin (bins I π), b ≠ r → 1 < bfLoad I π b + I.size (π j)) :
    ∃ (J : Instance) (σ : Order J),
      (∀ a, ∃ q : ℚ, J.size a = q) ∧ bins J σ = bins I π ∧ Feasible J (opt I) ∧
      J.n < I.n ∧ ¬ bins J σ ≤ (17 * opt J) / 10 := by
  let w := dropFiberKeepLast I π r j
  let hw := dropFiberKeepLast_pos I π r j
  let J := subwordInstance I w hw
  let σ : Order J := Equiv.refl _
  have hb : bins J σ = bins I π := (bins_subwordInstance I w hw).trans
    (dropFiberKeepLast_count I π r j href)
  obtain ⟨p, hp⟩ := (opt_spec I).2.1
  have hf : Feasible J (opt I) := feasible_subwordInstance I w hw
    (dropFiberKeepLast_nodup I π r j hj) p hp
  have ho : opt J ≤ opt I := (opt_spec J).2.2 _ hf
  refine ⟨J, σ, fun a => hrat (w.get a), hb, hf, dropFiberKeepLast_shorter I π r j k hj hk hjk, ?_⟩
  intro hc
  exact hbad (hb ▸ (hc.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 ho))))

/-- Consequence for a counterexample that already minimizes the first
lexicographic component: every receipt which all the other final bins reject
must be alone in its actual BF bin. -/
theorem minimal_violation_refused_receipt_singleton (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hmin : ∀ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) →
      (¬ bins J σ ≤ (17 * opt J) / 10) → I.n ≤ J.n)
    (r : Fin (bins I π)) (j : Fin I.n) (hj : destAt I π j = r.val)
    (href : ∀ b : Fin (bins I π), b ≠ r → 1 < bfLoad I π b + I.size (π j)) :
    receipts I π r.val I.n = {j} := by
  ext k
  simp only [mem_receipts, k.isLt, true_and, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hne
    obtain ⟨J, σ, hJrat, _, _, hlt, hJbad⟩ := normalize_refused_receipt I π hrat hbad r j k hj
      hk.symm (Ne.symm hne) href
    exact (not_lt_of_ge (hmin J σ hJrat hJbad)) hlt
  · rintro rfl
    exact hj.symm

/-- The actual condition (ii) of Lemma 4.1 on the final labelled trace. -/
def RefusedReceiptSingleton (I : Instance) (π : Order I) : Prop :=
  ∀ (r : Fin (bins I π)) (j : Fin I.n), destAt I π j = r.val →
    (∀ b : Fin (bins I π), b ≠ r → 1 < bfLoad I π b + I.size (π j)) →
    receipts I π r.val I.n = {j}

/-- Existential normalization to condition (ii) alone, by minimizing the
number of items over the actual rational violations. No other condition
of Lemma 4.1 is asserted by this minimization. -/
theorem exists_violation_normalized_ii
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      (¬ bins I π ≤ (17 * opt I) / 10) ∧ RefusedReceiptSingleton I π := by
  classical
  let P (n : ℕ) := ∃ (I : Instance) (π : Order I), I.n = n ∧
    (∀ a, ∃ q : ℚ, I.size a = q) ∧ ¬ bins I π ≤ (17 * opt I) / 10
  have hP : ∃ n, P n := by
    obtain ⟨I, π, hr, hb⟩ := hex
    exact ⟨I.n, I, π, rfl, hr, hb⟩
  obtain ⟨I, π, hn, hr, hb⟩ := Nat.find_spec hP
  have hmin (J : Instance) (σ : Order J) (hJr : ∀ a, ∃ q : ℚ, J.size a = q)
      (hJb : ¬ bins J σ ≤ (17 * opt J) / 10) : I.n ≤ J.n :=
    hn.le.trans (Nat.find_min' hP (show P J.n from ⟨J, σ, rfl, hJr, hJb⟩))
  exact ⟨I, π, hr, hb, minimal_violation_refused_receipt_singleton I π hr hb hmin⟩

end BFAbsolute.DosaSgall
