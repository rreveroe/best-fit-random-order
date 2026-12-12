import BFAsymptotic.EnvelopeChoices

namespace BFAsymptotic
open BFShared LiveLayerBox

private def triplePrecedes (a b : CoarseAtom) : Prop :=
  match a,b with
  | .triple v, .triple w => v < w
  | _, _ => False

def coarsePrecedes (a b : CoarseAtom) : Prop := a.phase < b.phase ∨ triplePrecedes a b

instance (a b : CoarseAtom) : Decidable (coarsePrecedes a b) := by
  cases a <;> cases b <;> simp only [coarsePrecedes, triplePrecedes] <;> infer_instance

/-- A nondeterministic, outer-layer-erased envelope. Eligibility of a
candidate alone does not suffice: any definitely eligible higher-priority
box (or tighter eligible N) blocks the candidate. -/
inductive CoarseStep (a : CoarseLetter) : List CoarseAtom → List CoarseAtom → Nat → Prop
  | openBin (s : List CoarseAtom) (h : ∀ b ∈ s, ¬ alwaysFits a b) :
      CoarseStep a s (s ++ [.single a]) 1
  | place (pre : List CoarseAtom) (b : CoarseAtom) (post : List CoarseAtom) (out : Option CoarseAtom)
      (hfit : mayFit a b)
      (hprior : ∀ c ∈ pre ++ b :: post, alwaysFits a c → ¬ coarsePrecedes c b)
      (hafter : out ∈ coarseAfter b a) :
      CoarseStep a (pre ++ b::post) (pre ++ out.toList ++ post) 0

/-- Because an opening appends exactly one live singleton and a placement
only keeps/replaces/loses the selected bin, the active count increases
exactly on a genuine opening. -/
theorem coarse_open_count (a : CoarseLetter) {s t : List CoarseAtom} {o : ℕ}
    (h : CoarseStep a s t o) : o = if s.length < t.length then 1 else 0 := by
  cases h with
  | openBin s _ => simp
  | place pre b post out _ _ _ => cases out <;> simp

private theorem no_strict_residual_predecessor (p : LayerScale) (a : LayerLetter)
    (pre : List LiveLayerBox) (b : LiveLayerBox) (post : List LiveLayerBox)
    (hle : ∀ c ∈ pre, p.size a ≤ c.free p → b.free p < c.free p)
    (hge : ∀ c ∈ post, p.size a ≤ c.free p → b.free p ≤ c.free p)
    (c : LiveLayerBox) (hc : c ∈ pre ++ b::post) (hf : p.size a ≤ c.free p) : ¬ c.free p < b.free p := by
  rcases List.mem_append.mp hc with hc | hc
  · exact not_lt_of_ge (hle c hc hf).le
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact lt_irrefl _
    · exact not_lt_of_ge (hge c hc hf)

private theorem coarsePrecedes_residual (p : LayerScale) (b c : LiveLayerBox)
    (hb : b.active p) (hc : c.active p) (h : coarsePrecedes (atomClass b) (atomClass c)) : b.free p < c.free p := by
  rcases h with h | h
  · exact phase_strict_free p b c hb hc (by simpa only [atom_phase] using h)
  · cases eh : atomClass b with
    | triple v =>
      cases ef : atomClass c with
      | triple w =>
        have h' : v < w := by simpa only [eh,ef,triplePrecedes] using h
        rw [triple_class_residual p b v eh, triple_class_residual p c w ef]
        exact add_lt_add_left (by exact_mod_cast h') _
      | _ => simp [eh,ef,triplePrecedes] at h
    | _ => simp [eh,triplePrecedes] at h

/-- L3-A-COARSE: every exact live step is included in the coarse envelope.
Actual preference is consumed twice: across phases and within the tightest
eligible N phase. The real opening indicator is not recomputed heuristically. -/
theorem layer_step_refines_coarse (p : LayerScale) (a : LayerLetter) {xs ys : List LiveLayerBox} {o : ℕ}
    (h : LayerStep p a xs ys o) (hx : ∀ b ∈ xs, b.active p) :
    CoarseStep (letterClass a) (xs.map atomClass) (ys.map atomClass) o := by
  cases h with
  | openBin s hf =>
    simp only [List.map_append, List.map_singleton, atomClass]
    apply CoarseStep.openBin
    intro c hc he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact (not_le_of_gt (hf b hb)) (always_fit_sound p a b (hx b hb) he)
  | place pre b post hfit hpre hpost =>
    let out := (after p b a).map atomClass
    have hafter : out ∈ coarseAfter (atomClass b) (letterClass a) := coarse_after_complete p b a
    have hfit' := possible_fit_complete p a b hfit
    have hm : (after p b a).toList.map atomClass = out.toList := by dsimp [out]; cases after p b a <;> rfl
    simp only [List.map_append,List.map_cons,hm]
    apply CoarseStep.place _ _ _ out hfit' _ hafter
    intro c hc ha hprior
    have hc' : c ∈ (pre ++ b::post).map atomClass := by simpa only [List.map_append,List.map_cons] using hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc'
    have hd' := always_fit_sound p a d (hx d hd) ha
    have hba := hx b (by simp)
    have hp := coarsePrecedes_residual p d b (hx d hd) hba hprior
    exact no_strict_residual_predecessor p a pre b post hpre hpost d hd hd' hp

/-- All shared states obtained from a genuine physical layered word admit
an ordered live representation; a location among filtered bins is never
confused with a location in the original bin list. -/
theorem reachable_active_representation (p : LayerScale) (word : List LayerLetter) :
    ∃ xs : List LiveLayerBox, activeLoads (minItem p) (runFrom [] (word.map (itemSize p))) = xs.map (load p) ∧
      ∀ b ∈ xs, b.active p := by
  induction word using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp⟩
  | append_singleton w a ih =>
    obtain ⟨xs,hx,hactive⟩ := ih
    obtain ⟨ys,_,hy,hyact⟩ := represented_shared_step p _ xs a hx hactive
    refine ⟨ys, ?_, hyact⟩
    rw [List.map_append,runFrom_append]
    exact hy

/-- The one-step coarse guarantee on every reachable physical layered word.
The step's reported reward equals the increase in the unfiltered BF bin
count, as well as the coarse active count opening indicator. -/
theorem reachable_coarse_step (p : LayerScale) (word : List LayerLetter) (a : LayerLetter) :
    let s := runFrom [] (word.map (itemSize p))
    let t := step s (itemSize p a)
    ∃ xs ys : List LiveLayerBox,
      activeLoads (minItem p) s = xs.map (load p) ∧
      activeLoads (minItem p) t = ys.map (load p) ∧
      CoarseStep (letterClass a) (xs.map atomClass) (ys.map atomClass) (t.length-s.length) := by
  dsimp only
  let s := runFrom [] (word.map (itemSize p))
  obtain ⟨xs,hx,ha⟩ := reachable_active_representation p word
  obtain ⟨ys,hstep,hy,_⟩ := represented_shared_step p s xs a hx ha
  refine ⟨xs,ys,hx,hy,?_⟩
  have h := layer_step_refines_coarse p a hstep ha
  have hr : (step s (itemSize p a)).length-s.length = opensAt s (itemSize p a) := by
    cases ht : target s (itemSize p a) <;> simp [step,opensAt,ht]
  rwa [hr]

end BFAsymptotic
