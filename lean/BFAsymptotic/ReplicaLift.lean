import BFAsymptotic.ReplicaHighMoment
import BFAsymptotic.EnvelopeEval

namespace BFAsymptotic
open LiveLayerBox BFShared

/-- A refined state includes its unfiltered shared BF list. The choice of
exact content witnesses is local and the same refined state is used on
successive steps, not re-selected after seeing a later arrival. -/
structure ReplicaLift where
  full : BFShared.State
  live : List LiveLayerBox
  projection : activeLoads (minItem replicaScale) full = live.map (load replicaScale)
  legal : ∀ b ∈ live, b.active replicaScale

namespace ReplicaLift

def empty : ReplicaLift := ⟨[], [], rfl, by simp⟩

def view (s : ReplicaLift) : List CoarseAtom := s.live.map atomClass

private theorem legal_step (s : ReplicaLift) (a : ReplicaType) :
    ∃ y, LayerStep replicaScale (replicaLetter a) s.live y (opensAt s.full (sizeOfType a)) ∧
      activeLoads (minItem replicaScale) (step s.full (sizeOfType a)) = y.map (load replicaScale) ∧
      ∀ b ∈ y, b.active replicaScale := by
  simpa only [replica_letter_size] using
    represented_shared_step replicaScale s.full s.live (replicaLetter a) s.projection s.legal

noncomputable def next (s : ReplicaLift) (a : ReplicaType) : ReplicaLift :=
  ⟨step s.full (sizeOfType a), Classical.choose (legal_step s a),
    (Classical.choose_spec (legal_step s a)).2.1, (Classical.choose_spec (legal_step s a)).2.2⟩

@[simp] theorem next_full (s : ReplicaLift) (a : ReplicaType) : (next s a).full = step s.full (sizeOfType a) := rfl

theorem next_layer_step (s : ReplicaLift) (a : ReplicaType) :
    LayerStep replicaScale (replicaLetter a) s.live (s.next a).live (opensAt s.full (sizeOfType a)) :=
  (Classical.choose_spec (legal_step s a)).1

theorem next_coarse_and_reward (s : ReplicaLift) (a : ReplicaType) :
    CoarseStep (letterClass (replicaLetter a)) s.view (s.next a).view
      ((s.next a).full.length-s.full.length) := by
  have h := layer_step_refines_coarse replicaScale (replicaLetter a)
      (Classical.choose_spec (legal_step s a)).1 s.legal
  change CoarseStep (letterClass (replicaLetter a)) s.view (s.next a).view (opensAt s.full (sizeOfType a)) at h
  have hr : (s.next a).full.length-s.full.length = opensAt s.full (sizeOfType a) := by
    rw [next_full]
    cases hu : target s.full (sizeOfType a) <;> simp [step,opensAt,hu]
  rwa [hr]

/-- The evaluator covers the actual successor including its reward. The
list picked for the next stock may be ordered differently, but has exactly
the coarse multiplicities. -/
theorem next_in_envelope_eval (s : ReplicaLift) (a : ReplicaType) :
    ∃ t, (t, (s.next a).full.length-s.full.length) ∈ envelopeEval (letterClass (replicaLetter a)) s.view ∧
      (t : EnvelopeStock) = ((s.next a).view : EnvelopeStock) :=
  stock_step_eval_complete _ (coarse_step_stock (s.next_coarse_and_reward a)) s.view rfl

/-- All finite lifted prefixes run exactly the shared BF on the same word. -/
theorem fold_full (s : ReplicaLift) (w : List ReplicaType) : (w.foldl next s).full = runFrom s.full (w.map sizeOfType) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change (w.foldl next (s.next a)).full = runFrom (step s.full (sizeOfType a)) (w.map sizeOfType)
    exact ih (s.next a)

/-- The finite-horizon high-zone estimate holds for the actual lifted
reference run, without any family of arbitrary stochastic coarse rules. -/
theorem actual_high_truncated_moment (n : ℕ) (s : ReplicaLift) :
    (replicaLetterLaw.iid n).average (fun w => (101/100 : ℝ)^
      truncatedExit next (fun x => CoarseAtom.mixed ∈ x.view) n s w) ≤ (5/4 : ℝ)^inventory s.view :=
  replica_high_truncated_exit next view (fun x a => ⟨_, next_coarse_and_reward x a⟩) n s

/-- Uniform expected high-exit time on the actual physical reference run,
in its finite-horizon approximation. -/
theorem actual_high_truncated_mean (n : ℕ) (s : ReplicaLift) :
    (3/23 : ℝ)*(replicaLetterLaw.iid n).average (fun w =>
      (truncatedExit next (fun x => CoarseAtom.mixed ∈ x.view) n s w : ℝ)) ≤ inventory s.view :=
  replica_high_truncated_mean next view (fun x a => ⟨_, next_coarse_and_reward x a⟩) n s

end ReplicaLift
end BFAsymptotic
