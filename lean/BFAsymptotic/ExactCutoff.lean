import BFAsymptotic.TierEval
import BFAsymptotic.ExactNodeDP

namespace BFAsymptotic.ExactNode
open TierKey

/-- State for the finite-clock certificate. The flag distinguishes the
initial empty state from a later empty state, which ends the cycle. -/
abbrev ClockStock := (List TierKey × ℕ) × Bool

def clockNext (s : ClockStock) (a : LayerLetter) : ClockStock :=
  (observeEval s.1 a,true)

def recordsFlag : CoarseAtom → Bool
  | .mixed | .outerPair | .single .outerSmall | .single .outerLarge => true
  | _ => false

theorem recordsFlag_spec (b : CoarseAtom) : recordsFlag b = true ↔ TierKey.recordFlag b := by
  cases b with
  | single a => cases a <;> simp [recordsFlag,recordFlag]
  | _ => simp [recordsFlag,recordFlag]

theorem records_coe (u : List CoarseAtom) : records (u : Multiset CoarseAtom) = u.countP recordsFlag := by
  classical
  unfold records
  rw [Multiset.filter_coe,Multiset.coe_card,List.countP_eq_length_filter]
  have he : (fun b => @decide (recordFlag b) (Classical.propDecidable _)) = recordsFlag := by
    funext b
    by_cases hb : recordFlag b
    · exact (decide_eq_true hb).trans ((recordsFlag_spec b).mpr hb).symm
    · exact (decide_eq_false hb).trans (Bool.eq_false_of_not_eq_true (fun h => hb ((recordsFlag_spec b).mp h))).symm
  rw [he]

def isDone (limit : ℕ) (s : ClockStock) : Bool :=
  s.2 && (s.1.1.isEmpty || decide (limit < (s.1.1.map coarse).countP recordsFlag))

def stepNet (c : ℚ) (s : ClockStock) (a : LayerLetter) : ℚ := (eval a s.1.1).2-c

def finish (settle : Multiset CoarseAtom → ℚ) (s : ClockStock) : ℚ := settle (s.1.1.map coarse : List CoarseAtom)

/-- The forced first arrival, active cutoff and settlement can all be
expressed in the same finite-clock recurrence. -/
noncomputable def exactWord (limit : ℕ) (settle : Multiset CoarseAtom → ℚ) (c : ℚ)
    (n : ℕ) (w : Fin n → LayerLetter) : ℚ :=
  score clockNext (fun s => isDone limit s = true) (stepNet c) (finish settle) n (([],0),false) w

private theorem fold_eq (s : ClockStock) (w : List LayerLetter) : (w.foldl clockNext s).1 = w.foldl observeEval s.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (clockNext s a)

private theorem fold_flag (s : ClockStock) (w : List LayerLetter) : (w.foldl clockNext s).2 = (s.2 || !w.isEmpty) := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => simpa [clockNext] using ih (clockNext s a)

private theorem stepNet_eq (c : ℚ) (s : ClockStock) (a : LayerLetter) :
    stepNet c s a = ((clockNext s a).1.2 : ℚ)-(s.1.2 : ℚ)-c := by
  dsimp [stepNet,clockNext,observeEval]
  push_cast
  ring

private theorem observation_fold (p : LayerScale) (w : List LayerLetter) (i : ℕ) :
    let s := (w.take i).foldl clockNext (([],0),false)
    (s.1.2,(s.1.1.map coarse : Multiset CoarseAtom)) = observation p w i := by
  dsimp only
  rw [fold_eq]
  exact eval_same_observation p w i

private theorem cutoff_test (p : LayerScale) (limit : ℕ) (w : List LayerLetter) (i : ℕ) (hi : 0 < i) (hn : i ≤ w.length) :
    isDone limit ((w.take i).foldl clockNext (([],0),false)) = true ↔
    (observation p w i).2 = 0 ∨ limit < records (observation p w i).2 := by
  let s := (w.take i).foldl clockNext (([],0),false)
  have ho := congrArg Prod.snd (observation_fold p w i)
  change (s.1.1.map coarse : Multiset CoarseAtom) = (observation p w i).2 at ho
  have hflag : s.2 = true := by
    unfold s
    rw [fold_flag]
    have hlen : (w.take i).length = i := by simp [Nat.min_eq_left hn]
    rcases h : w.take i with _ | ⟨x,xs⟩
    · rw [h] at hlen; simp at hlen; omega
    · rfl
  change isDone limit s = true ↔ _
  unfold isDone
  rw [hflag,Bool.true_and,Bool.or_eq_true_iff,decide_eq_true_eq,← ho,records_coe]
  constructor <;> intro h <;> rcases h with h | h
  · left; simp [List.isEmpty_iff.mp h]
  · exact Or.inr h
  · left
    have hz := congrArg Multiset.card h
    have he : s.1.1.length = 0 := by simpa only [Multiset.coe_card,List.length_map,Multiset.card_zero] using hz
    exact List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp he)
  · exact Or.inr h

/-- A bounded, given first stopping index gives exactly the prefix score.
The final step is paid even if it triggers the cutoff. -/
private theorem score_at {A X : Type*} (next : X → A → X) (cut : X → Prop)
    (g : X → ℕ) (finish : X → ℚ) (c : ℚ) (n : ℕ) (w : Fin n → A) (s : X) (i : ℕ)
    (hi : i ≤ n) (hgo : ∀ j < i, ¬cut (((List.ofFn w).take j).foldl next s))
    (hstop : i < n → cut (((List.ofFn w).take i).foldl next s)) :
    let t := ((List.ofFn w).take i).foldl next s
    score next cut (fun s a => (g (next s a) : ℚ)-g s-c) finish n s w =
      (g t : ℚ)-g s-c*i+finish t := by
  induction n generalizing i s with
  | zero => have h0 : i = 0 := Nat.eq_zero_of_le_zero hi; subst i; simp [score]
  | succ n ih =>
    cases i with
    | zero => have h := hstop (Nat.zero_lt_succ _); simp [score] at h ⊢; simp [h]
    | succ i =>
      have hs := hgo 0 (Nat.zero_lt_succ _)
      simp only [List.take_zero,List.foldl_nil] at hs
      simp only [score,if_neg hs]
      let a := w 0
      let u := Fin.tail w
      have hgt (j : ℕ) (hj : j < i) : ¬cut (((List.ofFn u).take j).foldl next (next s a)) := by
        have ht := hgo (j+1) (Nat.succ_lt_succ hj)
        rw [List.ofFn_succ,List.take_succ_cons,List.foldl_cons] at ht
        exact ht
      have hst (hj : i < n) : cut (((List.ofFn u).take i).foldl next (next s a)) := by
        have ht := hstop (Nat.succ_lt_succ hj)
        rw [List.ofFn_succ,List.take_succ_cons,List.foldl_cons] at ht
        exact ht
      rw [ih u (next s a) i (Nat.le_of_succ_le_succ hi) hgt hst,
        List.ofFn_succ,List.take_succ_cons,List.foldl_cons]
      let t := ((List.ofFn u).take i).foldl next (next s a)
      change (g (next s a) : ℚ)-g s-c + ((g t : ℚ)-g (next s a)-c*i+finish t) =
        (g t : ℚ)-g s-c*(↑(i+1) : ℚ)+finish t
      push_cast
      ring

/-- Node arithmetic based on the executable key steps computes exactly
one actual physical cutoff score, not an envelope statistic. -/
theorem exact_word_eq (p : LayerScale) (limit : ℕ) (settle : Multiset CoarseAtom → ℚ)
    (c : ℚ) (n : ℕ) (w : Fin n → LayerLetter) :
    exactWord limit settle c n w = cutoffScore limit p settle c (List.ofFn w) := by
  classical
  let u := List.ofFn w
  let i := cutTime limit p u
  have hlen : u.length = n := List.length_ofFn
  have hs (hn : 0 < n) : isCut limit p u i := by
    have hu : u ≠ [] := List.length_pos_iff.mp (hlen.symm ▸ hn)
    unfold i cutTime
    rw [dif_neg hu]
    exact Nat.find_spec _
  have hi : i ≤ n := by
    by_cases hn : 0 < n
    · exact (hs hn).2.1.trans_eq hlen
    · have he : n = 0 := by omega
      have hnil : u = [] := List.length_eq_zero_iff.mp (hlen.trans he)
      simp [i,cutTime,hnil]
  have hgo : ∀ j < i, ¬ (isDone limit ((u.take j).foldl clockNext (([],0),false)) = true) := by
    intro j hj
    cases j with
    | zero => simp [isDone]
    | succ j =>
      intro hd
      have hjn : j+1 ≤ u.length := by omega
      have hu : u ≠ [] := List.length_pos_iff.mp (by omega)
      have he : isCut limit p u (j+1) := ⟨Nat.zero_lt_succ _,hjn,Or.inr ((cutoff_test p limit u (j+1) (Nat.zero_lt_succ _) hjn).mp hd)⟩
      unfold i cutTime at hj
      rw [dif_neg hu] at hj
      exact (not_lt_of_ge (Nat.find_min' _ he)) hj
  have hstop : i < n → isDone limit ((u.take i).foldl clockNext (([],0),false)) = true := by
    intro h
    obtain ⟨h0,hk,he⟩ := hs (Nat.zero_le i |>.trans_lt h)
    exact (cutoff_test p limit u i h0 hk).mpr (he.resolve_left (by omega))
  have he : stepNet c = fun (s : ClockStock) a => ((clockNext s a).1.2 : ℚ)-(s.1.2 : ℚ)-c :=
    funext (fun s => funext (stepNet_eq c s))
  unfold exactWord
  rw [he,score_at clockNext (fun s => isDone limit s = true) (fun s => s.1.2) (finish settle) c n w (([],0),false) i hi hgo hstop]
  let t := (u.take i).foldl clockNext (([],0),false)
  have ho : (t.1.2,(t.1.1.map coarse : Multiset CoarseAtom)) = observation p u i := observation_fold p u i
  have ha := congrArg Prod.fst ho
  have hb := congrArg Prod.snd ho
  change (t.1.2 : ℚ) - (0 : ℕ) - c*i + finish settle t = _
  change (t.1.2 : ℚ) - (0 : ℕ) - c*i + settle (t.1.1.map coarse : List CoarseAtom) =
    ((observation p u i).1 : ℚ)-c*i+settle (observation p u i).2
  simp only [Nat.cast_zero,sub_zero]
  rw [show t.1.2 = (observation p u i).1 from ha,show (t.1.1.map coarse : Multiset CoarseAtom) = (observation p u i).2 from hb]

end BFAsymptotic.ExactNode
