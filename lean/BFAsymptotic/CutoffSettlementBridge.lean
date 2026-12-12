import BFAsymptotic.ExactCutoff
import BFAsymptotic.CoarseSettlement
import BFAsymptotic.ReplicaCensor

namespace BFAsymptotic.Bellman
open ExactNode TierKey BFShared

private theorem key_stock_coarse (u : List TierKey) (live : List LiveLayerBox)
    (h : (u : Bag) = stock live) :
    (u.map coarse : EnvelopeStock) = ((live.map atomClass : List CoarseAtom) : EnvelopeStock) := by
  have he := congrArg (Multiset.map coarse) h
  have hc : coarse ∘ ofBox = atomClass := funext coarse_ofBox
  simpa only [stock,Multiset.map_coe,List.map_map,hc] using he

private theorem done_agrees {D : Data} (V : Valid D) (s : State D) (u : List TierKey × ℕ)
    (h : (u.1 : Bag) = stock s.physical.live) :
    isDone 3 (u,true) = true ↔ ¬goes (s,[]) ∨ 3 < layerRecords s.physical.view := by
  have he := key_stock_coarse u.1 s.physical.live h
  change (u.1.map coarse : EnvelopeStock) = (s.physical.view : EnvelopeStock) at he
  have hrec := congrArg records he
  rw [records_coe,records_coe] at hrec
  change (u.1.map coarse).countP ExactNode.recordsFlag = layerRecords s.physical.view at hrec
  have hempty : u.1.isEmpty = true ↔ s.physical.view = [] := by
    have hl : u.1.length = s.physical.view.length := by
      simpa only [Multiset.coe_card,List.length_map] using congrArg Multiset.card he
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hl, List.length_eq_zero_iff]
  unfold isDone
  simp only [Bool.true_and,Bool.or_eq_true_iff,decide_eq_true_eq,hrec,hempty,s.empty_iff V,goes,not_not]

private theorem net_agrees {D : Data} (s : State D) (u : List TierKey × ℕ)
    (h : (u.1 : Bag) = stock s.physical.live) (ha : TierKey.sparse s.physical.live) (a : ReplicaType) :
    (stepNet rate (u,true) (replicaLetter a) : ℝ) = State.net s.physical a := by
  let t : Lifted replicaScale := ⟨s.physical.full,s.physical.live,s.physical.projection,s.physical.legal,ha⟩
  have ho := (eval_refines t (replicaLetter a) u.1 h).2
  change (eval (replicaLetter a) u.1).2 = opensAt s.physical.full (LiveLayerBox.itemSize replicaScale (replicaLetter a)) at ho
  unfold stepNet State.net State.reward
  push_cast
  rw [ho,replica_letter_size]
  have he : opensAt s.physical.full (sizeOfType a) = (s.physical.next a).full.length-s.physical.full.length := by
    rw [ReplicaLift.next_full]
    cases e : target s.physical.full (sizeOfType a) <;> simp [step,opensAt,e]
  rw [he]

private theorem relate_next {D : Data} (V : Valid D) (s : State D) (u : List TierKey × ℕ)
    (h : (u.1 : Bag) = stock s.physical.live) (ha : TierKey.sparse s.physical.live) (a : ReplicaType) :
    ((observeEval u (replicaLetter a)).1 : Bag) = stock (s.next V a).physical.live ∧ TierKey.sparse (s.next V a).physical.live := by
  have hs := s.physical.next_layer_step a
  have hc := refines replicaScale (replicaLetter a) hs s.physical.legal
  have he := eval_move (replicaLetter a) u.1
  rw [h] at he
  have hv := (move_unique (stock_comparable _ ha) he hc).1
  refine ⟨(canonical_bag _).trans hv,sparse_step _ _ hs ha s.physical.legal⟩

/-- Compare the rational cutoff score to the actual, already certified,
Bellman lower settlement. Compare pointwise at the same clock. -/
private theorem rational_stopped_le {D : Data} (V : Valid D) (settle : EnvelopeStock → ℚ)
    (hsettle : ∀ s : State D, (settle (s.physical.view : EnvelopeStock) : ℝ) ≤ s.L) (n : ℕ)
    (w : Fin n → ReplicaType) (t : Tracked D) (u : List TierKey × ℕ)
    (h : (u.1 : Bag) = stock t.1.physical.live) (ha : TierKey.sparse t.1.physical.live) :
    (ExactNode.score clockNext (fun s => isDone 3 s = true) (stepNet rate) (finish settle) n
      (u,true) (replicaLetter ∘ w) : ℝ) ≤
      stoppedNet (advance V) goes (fun s => 3 < layerRecords s.1.physical.view) pay lower n t w := by
  have finish_le (t : Tracked D) (u : List TierKey × ℕ) (h : (u.1 : Bag) = stock t.1.physical.live) :
      (finish settle (u,true) : ℝ) ≤ lower t := by
    unfold finish lower
    rw [key_stock_coarse u.1 t.1.physical.live h]
    exact hsettle t.1
  induction n generalizing t u with
  | zero => exact finish_le t u h
  | succ n ih =>
    have he : isDone 3 (u,true) = true ↔ ¬(goes t ∧ ¬3 < layerRecords t.1.physical.view) := by
      rw [done_agrees V t.1 u h]
      unfold goes
      by_cases h0 : t.1.index = 0 <;> simp [h0]
    by_cases hs : goes t ∧ ¬3 < layerRecords t.1.physical.view
    · have hn : ¬isDone 3 (u,true) = true := fun hh => he.mp hh hs
      rw [ExactNode.score,if_neg hn,stoppedNet,if_pos hs]
      push_cast
      rw [show (replicaLetter ∘ w) 0 = replicaLetter (w 0) from rfl,net_agrees t.1 u h ha (w 0)]
      obtain ⟨h1,h2⟩ := relate_next V t.1 u h ha (w 0)
      exact add_le_add_left (ih (Fin.tail w) (advance V t (w 0)) (observeEval u (replicaLetter (w 0))) h1 h2) _
    · rw [ExactNode.score,if_pos (he.mpr hs),stoppedNet,if_neg hs]
      exact finish_le t u h

theorem rational_cutoff_le_signed {D : Data} (V : Valid D) (settle : EnvelopeStock → ℚ)
    (hsettle : ∀ s : State D, (settle (s.physical.view : EnvelopeStock) : ℝ) ≤ s.L)
    (n : ℕ) (w : Fin (n+1) → ReplicaType) :
    (cutoffScore 3 replicaScale settle rate (List.ofFn (replicaLetter ∘ w)) : ℝ) ≤
      signedCut V (fun s => 3 < layerRecords s.1.physical.view) (n+1) w := by
  rw [← exact_word_eq replicaScale 3 settle rate (n+1)]
  let u : List TierKey × ℕ := ([],0)
  let t : Tracked D := (State.start D V,[])
  have ha : TierKey.sparse t.1.physical.live := by simp [t,State.start,ReplicaLift.empty,TierKey.sparse]
  have hb : (u.1 : Bag) = stock t.1.physical.live := rfl
  have ho := net_agrees t.1 u hb ha (w 0)
  obtain ⟨h1,h2⟩ := relate_next V t.1 u hb ha (w 0)
  have h := rational_stopped_le V settle hsettle n (Fin.tail w) (advance V t (w 0)) (observeEval u (replicaLetter (w 0))) h1 h2
  unfold exactWord signedCut
  rw [ExactNode.score,if_neg (by decide)]
  push_cast
  exact add_le_add_left h _ |>.trans_eq (by unfold pay t; rw [← ho]; rfl)

end BFAsymptotic.Bellman
