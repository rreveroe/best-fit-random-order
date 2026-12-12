import BFAsymptotic.WarmJointTrials
import BFAsymptotic.WarmSSInterface

namespace BFAsymptotic.WarmClock
open WarmSampling
open scoped Classical

noncomputable section
variable {A B : Type*}

/-- One interface with two already completed adjacent groups. Left
vertices are distinct completions; right vertices are distinct real
trial visits. This structure has no fields recording successful service. -/
structure SSObservedInterface (I : Input A) (label : B → A) (start stop g : ℕ) where
  births : Fin g ↪ Clock I
  requests : Fin (2*g) ↪ Clock I
  later : ∀ j i, births j < requests i
  inside : ∀ j, (births j).val < stop
  left : ∀ j, PairCompletion I start (births j)
  trials : ∀ j, EpochTrials (left j)
  supplyWord : Fin g → B × B
  requestWord : Fin (2*g) → B
  first : ∀ j, SmallAt I (trials j).firstTrial (label (supplyWord j).1)
  second : ∀ j, SmallAt I (trials j).secondTrial (label (supplyWord j).2)
  visit : ∀ i, SmallAt I (requests i) (label (requestWord i))

private theorem eligible_unmarked (mark : B → Prop) {g : ℕ} {w : Fin (2*g) → B}
    {i : Fin (2*g)} (h : i ∈ eligibleIndices mark w) : ¬ mark (w i) :=
  (Finset.mem_filter.mp h).2

/-- Realize an SS interface score by a no-reuse virtual matching. The
joint original-clock charge subsequently deletes polluted supplies;
we do not condition the score on having physical (unpolluted) seeds. -/
theorem SSObservedInterface.match_on_clock {I : Input A} {label : B → A} {start stop g : ℕ}
    (S : SSObservedInterface I label start stop g) (reserved : Finset A) :
    ∃ E : Finset (Clock I × Clock I),
      ssMatch (I.size ∘ label) (fun a => label a ∈ reserved) S.supplyWord S.requestWord ≤ E.card ∧ NoReuse I E ∧
      (∀ b t, (b,t) ∈ E → Eligible reserved false I t ∧ Nonempty (VirtualSS I start stop b t)) ∧
      (∀ b t, (b,t) ∈ E → (∃ j, S.births j = b) ∧ ∃ i, S.requests i = t) := by
  let U := eligibleIndices (fun a => label a ∈ reserved) S.requestWord
  obtain ⟨V,hV,L,hL⟩ := nestedMatch_exists (fun j => pairRoom (I.size ∘ label) (S.supplyWord j))
    (fun i : ↥U => I.size (label (S.requestWord i.val)))
  let b (i : ↥V) := S.births (L i)
  let r (i : ↥V) := S.requests i.val.val
  have hb : Function.Injective b := S.births.injective.comp L.injective
  have hr : Function.Injective r := fun i j h => Subtype.ext (Subtype.ext (S.requests.injective h))
  let ei : ↥V ↪ (Clock I × Clock I) := ⟨fun i => (b i,r i),fun _ _ h => hb (congrArg Prod.fst h)⟩
  let E := Finset.univ.map ei
  have hm (x y : Clock I) (h : (x,y) ∈ E) : ∃ i, b i = x ∧ r i = y := by
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
    exact ⟨i,congrArg Prod.fst he,congrArg Prod.snd he⟩
  refine ⟨E,by simpa [E,ssMatch,U] using hV,⟨?_,?_⟩,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨i,hi₁,hi₂⟩ := hm x y hy
    obtain ⟨j,hj₁,hj₂⟩ := hm x z hz
    rw [← hi₂,← hj₂,hb (hi₁.trans hj₁.symm)]
  · intro x y z hx hy
    obtain ⟨i,hi₁,hi₂⟩ := hm x z hx
    obtain ⟨j,hj₁,hj₂⟩ := hm y z hy
    rw [← hi₁,← hj₁,hr (hi₂.trans hj₂.symm)]
  · intro x y h
    obtain ⟨i,rfl,rfl⟩ := hm x y h
    have hfree : label (S.requestWord i.val.val) ∉ reserved := eligible_unmarked (fun a => label a ∈ reserved) i.val.property
    refine ⟨⟨label (S.requestWord i.val.val),S.visit _,by simp [hfree]⟩,?_⟩
    exact ⟨⟨S.left (L i),S.trials (L i),S.inside (L i),label (S.supplyWord (L i)).1,label (S.supplyWord (L i)).2,
      label (S.requestWord i.val.val),S.first _,S.second _,S.visit _,S.later _ _,hL i⟩⟩
  · intro x y h
    obtain ⟨i,hi,hj⟩ := hm x y h
    exact ⟨⟨L i,hi⟩,⟨i.val.val,hj⟩⟩

end
end BFAsymptotic.WarmClock
