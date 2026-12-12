import BFAsymptotic.ExactCutoff
import BFAsymptotic.CutoffLaw

namespace BFAsymptotic.ExactNode
open TierKey Finset

/-- Drop the accumulated opening count from the transition table. It is
paid by `stepNet` incrementally and never affects a physical decision. -/
abbrev NodeStock := List TierKey × Bool

def forget (s : ClockStock) : NodeStock := (s.1.1,s.2)
def remember (s : NodeStock) : ClockStock := ((s.1,0),s.2)
def nextNode (s : NodeStock) (a : LayerLetter) : NodeStock := forget (clockNext (remember s) a)
def stopNode (limit : ℕ) (s : NodeStock) : Bool := isDone limit (remember s)
def payNode (c : ℚ) (s : NodeStock) (a : LayerLetter) : ℚ := stepNet c (remember s) a

theorem score_forget (limit : ℕ) (settle : Multiset CoarseAtom → ℚ) (c : ℚ) (n : ℕ)
    (s : ClockStock) (w : Fin n → LayerLetter) :
    score clockNext (fun s => isDone limit s = true) (stepNet c) (finish settle) n s w =
      score nextNode (fun s => stopNode limit s = true) (payNode c) (finish settle ∘ remember) n (forget s) w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hs : isDone limit s = true
    · have ht : stopNode limit (forget s) = true := hs
      rw [score,score,if_pos hs,if_pos ht]
      rfl
    · have ht : ¬stopNode limit (forget s) = true := hs
      rw [score,score,if_neg hs,if_neg ht,ih]
      rfl

theorem score_pullback {A X : Type*} (types : A → LayerLetter)
    (next : X → LayerLetter → X) (cut : X → Prop) (pay : X → LayerLetter → ℚ) (finish : X → ℚ)
    (n : ℕ) (s : X) (w : Fin n → A) :
    score next cut pay finish n s (types ∘ w) =
      score (fun s a => next s (types a)) cut (fun s a => pay s (types a)) finish n s w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hs : cut s
    · rw [score,score,if_pos hs,if_pos hs]
    · simp only [score,if_neg hs]
      exact congrArg (fun t => pay s (types (w 0))+t) (ih (next s (types (w 0))) (Fin.tail w))

/-- The finite score on an independent alphabet, in the exact recurrence
form used by the node certificate. -/
theorem node_average_recurrence_form (n limit k : ℕ) (p : LayerScale)
    (settle : Multiset CoarseAtom → ℚ) (c : ℚ) :
    nodeAverage n limit k p settle c = mean (nodeMass k) n
      (score (fun s a => nextNode s (letterOfNode a)) (fun s => stopNode limit s = true)
        (fun s a => payNode c s (letterOfNode a)) (finish settle ∘ remember) n ([],false)) := by
  unfold nodeAverage mean
  apply sum_congr rfl
  intro w _
  rw [← exact_word_eq p limit settle c]
  unfold exactWord
  rw [score_forget,score_pullback]
  rfl

/-- Once a word is censored, its live outer tiers are never used again.
Erasing them at that point collapses the fourth-record boundary to a
small set of exact terminal keys. -/
def eraseTier : TierKey → TierKey
  | .mixed _ => .mixed 0
  | .outerPair _ => .outerPair 0
  | .single (.small (.outer _)) => .single (.small (.outer 0))
  | .single (.large _) => .single (.large 0)
  | b => b

@[simp] theorem eraseTier_coarse (b : TierKey) : (eraseTier b).coarse = b.coarse := by
  cases b with
  | single a => cases a with | small a => cases a <;> rfl | large _ => rfl
  | _ => rfl

def sealStock (limit : ℕ) (s : NodeStock) : NodeStock :=
  if stopNode limit s then (canonical (s.1.map eraseTier),s.2) else s

theorem seal_stop (limit : ℕ) (s : NodeStock) : stopNode limit (sealStock limit s) = stopNode limit s := by
  unfold sealStock
  split
  · have he : (canonical (s.1.map eraseTier) |>.map coarse : Multiset CoarseAtom) = (s.1.map coarse : List CoarseAtom) := by
      have h := congrArg (Multiset.map coarse) (canonical_bag (s.1.map eraseTier))
      have hf : coarse ∘ eraseTier = coarse := funext eraseTier_coarse
      simpa only [Multiset.map_coe,List.map_map,hf] using h
    have hc := congrArg records he
    rw [records_coe,records_coe] at hc
    have hl : (canonical (s.1.map eraseTier)).isEmpty = s.1.isEmpty := by
      have hp := Multiset.coe_eq_coe.mp (canonical_bag (s.1.map eraseTier))
      have hn := hp.length_eq
      rw [List.length_map] at hn
      apply Bool.eq_iff_iff.mpr
      rw [List.isEmpty_iff,List.isEmpty_iff,← List.length_eq_zero_iff,hn,List.length_eq_zero_iff]
    unfold stopNode isDone remember
    rw [hl,hc]
  · rfl

theorem seal_finish (limit : ℕ) (f : Multiset CoarseAtom → ℚ) (s : NodeStock) :
    finish f (remember (sealStock limit s)) = finish f (remember s) := by
  unfold sealStock
  split
  · unfold finish remember
    apply congrArg f
    have h := congrArg (Multiset.map coarse) (canonical_bag (s.1.map eraseTier))
    have hf : coarse ∘ eraseTier = coarse := funext eraseTier_coarse
    simpa only [Multiset.map_coe,List.map_map,hf] using h
  · rfl

def sealedNext (limit : ℕ) (s : NodeStock) (a : LayerLetter) : NodeStock := sealStock limit (nextNode s a)

theorem sealed_score {A : Type*} (types : A → LayerLetter) (limit : ℕ) (settle : Multiset CoarseAtom → ℚ) (c : ℚ)
    (n : ℕ) (s : NodeStock) (w : Fin n → A) :
    score (fun s a => sealedNext limit s (types a)) (fun s => stopNode limit s = true)
      (fun s a => payNode c s (types a)) (finish settle ∘ remember) n (sealStock limit s) w =
    score (fun s a => nextNode s (types a)) (fun s => stopNode limit s = true)
      (fun s a => payNode c s (types a)) (finish settle ∘ remember) n s w := by
  induction n generalizing s with
  | zero => exact seal_finish limit settle s
  | succ n ih =>
    by_cases hs : stopNode limit s = true
    · have ht : stopNode limit (sealStock limit s) = true := (seal_stop limit s).trans hs
      rw [score,score,if_pos ht,if_pos hs]
      exact seal_finish limit settle s
    · have he : sealStock limit s = s := by unfold sealStock; rw [if_neg hs]
      rw [he,score,score,if_neg hs,if_neg hs]
      exact congrArg (fun x => payNode c s (types (w 0))+x) (ih (nextNode s (types (w 0))) (Fin.tail w))

end BFAsymptotic.ExactNode
