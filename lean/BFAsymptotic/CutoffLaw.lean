import BFAsymptotic.CutoffDegree
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BFAsymptotic.TierKey
open Finset

abbrev NodeLetter (k : ℕ) := Fin 4 ⊕ (Bool × Fin k)

def color {k : ℕ} : NodeLetter k → Color
  | .inl s => .inl s
  | .inr (b,_) => .inr b

def letterOfNode {k : ℕ} : NodeLetter k → LayerLetter
  | .inl j => .small (.inner j)
  | .inr (false,i) => .small (.outer (embedTier i))
  | .inr (true,i) => .large (embedTier i)

def colorWeight : Color → ℕ
  | .inl j => ![3,3,1,1] j
  | .inr false => 10
  | .inr true => 5

def colorMass (a : Color) : ℚ := (colorWeight a : ℚ)/23

def nodeMass (k : ℕ) (a : NodeLetter k) : ℚ :=
  if outer (color a) then colorMass (color a)/k else colorMass (color a)

noncomputable section

def fillNode {n k : ℕ} (t : Fin n → Color) (x : Fin (outCount t) → Fin k) (i : Fin n) : NodeLetter k :=
  match h : t i with
  | .inl j => .inl j
  | .inr b => .inr (b,x (Fintype.equivFin (OuterPos t) ⟨i,by rw [h]; rfl⟩))

@[simp] theorem color_fill {n k : ℕ} (t : Fin n → Color) (x : Fin (outCount t) → Fin k) (i : Fin n) :
    color (fillNode t x i) = t i := by
  unfold fillNode
  split <;> simp_all [color]

private theorem paint_fill {n k : ℕ} (t : Fin n → Color) (x : Fin (outCount t) → Fin k) (i : Fin n) :
    letterOfNode (fillNode t x i) = paint t (embedTier ∘ x) i := by
  unfold fillNode paint
  split <;> split <;> simp_all [letterOfNode]
  · next b hb hf => have he : b = false := Sum.inr.inj (hb.symm.trans hf); subst b; rfl
  · next b hb hf => have he : b = true := Sum.inr.inj (hb.symm.trans hf); subst b; rfl

private def nodeTier {k : ℕ} (a : NodeLetter k) : Option (Fin k) :=
  match a with | .inl _ => none | .inr (_,j) => some j

/-- The six-type word and the filling of its outer positions jointly
identify every fully typed word, exactly once. -/
def fillEquiv (n k : ℕ) : (Σ t : Fin n → Color, Fin (outCount t) → Fin k) ≃ (Fin n → NodeLetter k) := by
  classical
  refine Equiv.ofBijective (fun z => fillNode z.1 z.2) ⟨?_,?_⟩
  · rintro ⟨t,x⟩ ⟨u,y⟩ h
    change fillNode t x = fillNode u y at h
    have ht : t = u := funext fun i => by simpa only [color_fill] using congrArg color (congrFun h i)
    subst u
    congr 1
    funext j
    let e := Fintype.equivFin (OuterPos t)
    let i := e.symm j
    have hi : e i = j := e.apply_symm_apply j
    have he := congrFun h i.val
    unfold fillNode at he
    split at he
    · next s hs =>
      have hpos := i.property
      rw [hs] at hpos
      contradiction
    · next b hb =>
      have hx : x (e i) = y (e i) := by simpa [hb,e] using he
      simpa only [hi] using hx
  · intro w
    let t : Fin n → Color := color ∘ w
    let e := Fintype.equivFin (OuterPos t)
    let x (j : Fin (outCount t)) : Fin k :=
      let i := e.symm j
      (nodeTier (w i.val)).get (by
        have h := i.property
        change outer (color (w i.val)) = true at h
        cases he : w i.val with
        | inl s => rw [he] at h; contradiction
        | inr a => cases a; rfl)
    refine ⟨⟨t,x⟩,?_⟩
    funext i
    change fillNode t x i = w i
    cases h : w i with
    | inl j =>
      have hh : t i = .inl j := by change color (w i) = _; rw [h]; rfl
      unfold fillNode
      split <;> simp_all
    | inr a =>
      obtain ⟨b,j⟩ := a
      have hh : t i = .inr b := by change color (w i) = _; rw [h]; rfl
      let z : OuterPos t := ⟨i,by rw [hh]; rfl⟩
      have hz : e.symm (e z) = z := e.symm_apply_apply z
      have hx : x (e z) = j := by
        dsimp only [x]
        rw [hz]
        have h' : nodeTier (w z.val) = some j := congrArg nodeTier h
        simp only [h',Option.get_some]
      unfold fillNode
      split
      · simp_all
      · next b' hb' =>
        have he : b' = b := Sum.inr.inj (hb'.symm.trans hh)
        subst b'
        exact congrArg (fun y => (Sum.inr (b,y) : NodeLetter k)) hx

private theorem fill_weight {n k : ℕ} (t : Fin n → Color) (x : Fin (outCount t) → Fin k) :
    (∏ i, nodeMass k (fillNode t x i)) = (∏ i, colorMass (t i))/(k:ℚ)^(outCount t) := by
  classical
  have he (i : Fin n) : nodeMass k (fillNode t x i) =
      colorMass (t i) * (if outer (t i) = true then (k:ℚ)⁻¹ else 1) := by
    unfold nodeMass
    rw [color_fill]
    split <;> simp [*,div_eq_mul_inv]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,div_eq_mul_inv,inv_pow]
  congr 2
  simp [outCount,OuterPos,Fintype.card_subtype]

/-- Exact finite independent expectation on each node's alphabet, not a
statement about stationary distribution or cycle moments at those nodes. -/
def nodeAverage (n limit k : ℕ) (p : LayerScale) (settle : Multiset CoarseAtom → ℚ) (c : ℚ) : ℚ :=
  ∑ w : Fin n → NodeLetter k, (∏ i, nodeMass k (w i)) * cutoffScore limit p settle c (List.ofFn (letterOfNode ∘ w))

theorem nodeAverage_split (n limit k : ℕ) (p : LayerScale) (settle : Multiset CoarseAtom → ℚ) (c : ℚ) :
    nodeAverage n limit k p settle c = ∑ t : Fin n → Color, (∏ i, colorMass (t i)) *
      ((∑ x : Fin (outCount t) → Fin k, evaluatedCut t limit p settle c k x)/(k:ℚ)^(outCount t)) := by
  classical
  unfold nodeAverage
  rw [← (fillEquiv n k).sum_comp]
  change (∑ z : Σ t : Fin n → Color, Fin (outCount t) → Fin k,
    (∏ i, nodeMass k (fillNode z.1 z.2 i)) * cutoffScore limit p settle c (List.ofFn (letterOfNode ∘ fillNode z.1 z.2))) = _
  rw [Fintype.sum_sigma (fun z : Σ t : Fin n → Color, Fin (outCount t) → Fin k =>
    (∏ i, nodeMass k (fillNode z.1 z.2 i)) * cutoffScore limit p settle c (List.ofFn (letterOfNode ∘ fillNode z.1 z.2)))]
  apply sum_congr rfl
  intro t ht
  have he (x : Fin (outCount t) → Fin k) : letterOfNode ∘ fillNode t x = paint t (embedTier ∘ x) := funext (paint_fill t x)
  simp_rw [he,fill_weight]
  change (∑ x, ((∏ i, colorMass (t i))/(k:ℚ)^(outCount t)) * evaluatedCut t limit p settle c k x) = _
  rw [← Finset.mul_sum]
  ring

/-- The fixed 22-step/3-record scores at 1 through 256 tiers lie on a
single rational polynomial of degree at most 21 in the inverse tier count. -/
theorem nodeAverage_degree (p : ℕ → LayerScale) (settle : Multiset CoarseAtom → ℚ) (c : ℚ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 21 ∧ ∀ k : ℕ, 0 < k → k ≤ 256 →
      P.eval (1/(k:ℚ)) = nodeAverage 22 3 k (p k) settle c := by
  obtain ⟨P,hP,h⟩ := mixed_cutoff_degree 22 3 p settle c (fun t => ∏ i, colorMass (t i))
  exact ⟨P,hP, fun k hk hK => (h k hk hK).trans (nodeAverage_split 22 3 k (p k) settle c).symm⟩

end
end BFAsymptotic.TierKey
