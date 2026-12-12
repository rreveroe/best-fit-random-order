import BFAsymptotic.TierCut
import BFAsymptotic.WeakOrderFibers

namespace BFAsymptotic.TierKey
open Finset

abbrev Color := Fin 4 ⊕ Bool

def outer : Color → Bool
  | .inl _ => false
  | .inr _ => true

abbrev OuterPos {n : ℕ} (t : Fin n → Color) := {i : Fin n // outer (t i) = true}

def outCount {n : ℕ} (t : Fin n → Color) : ℕ := Fintype.card (OuterPos t)

noncomputable section

def paint {n : ℕ} (t : Fin n → Color) (x : Fin (outCount t) → Tier) (i : Fin n) : LayerLetter :=
  match h : t i with
  | .inl j => .small (.inner j)
  | .inr false => .small (.outer (x (Fintype.equivFin (OuterPos t) ⟨i,by rw [h]; rfl⟩)))
  | .inr true => .large (x (Fintype.equivFin (OuterPos t) ⟨i,by rw [h]; rfl⟩))

private theorem paint_rename {n : ℕ} (t : Fin n → Color) (R : Renaming) (x : Fin (outCount t) → Tier)
    (i : Fin n) : R.letter (paint t x i) = paint t (R.apply ∘ x) i := by
  unfold paint
  split <;> rfl

private theorem paint_on {n : ℕ} (t : Fin n → Color) (R : Renaming) (x : Fin (outCount t) → Tier)
    (hx : ∀ i, x i ∈ R.support) (i : Fin n) : R.letterOn (paint t x i) := by
  unfold paint
  split <;> first | exact hx _ | trivial

/-- Even for different numbers of populated layers, both physical runs
can use the same 256-slot vocabulary. A scale may vary independently. -/
def embedTier {k : ℕ} (i : Fin k) : Tier := ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩

private theorem embedTier_val {k : ℕ} (hk : k ≤ 256) (i : Fin k) : (embedTier i).val = i.val :=
  Nat.mod_eq_of_lt (i.isLt.trans_le hk)

private def subsetRename {k j : ℕ} (s : TierSubset k j) (hk : k ≤ 256) : Renaming where
  support := {i | i.val < j}
  apply i := if h : i.val < j then embedTier (subsetParam s ⟨i.val,h⟩) else 0
  strict := by
    intro i hi u hu hiu
    change i.val < j at hi
    change u.val < j at hu
    dsimp only
    rw [dif_pos hi,dif_pos hu]
    change (embedTier _).val < (embedTier _).val
    rw [embedTier_val hk,embedTier_val hk]
    exact (subsetParam s).strictMono (show (⟨i.val,hi⟩ : Fin j) < ⟨u.val,hu⟩ from hiu)

private theorem subset_bound {k j : ℕ} (s : TierSubset k j) : j ≤ k := by
  have hcard := (mem_powersetCard.mp s.property).2
  rw [← hcard]; exact s.val.card_le_univ.trans_eq (Fintype.card_fin k)

/-- Rational corrected score conditional on a fixed word of six coarse
types. The fixed rational boundary function is not interpolated itself. -/
def evaluatedCut {n : ℕ} (t : Fin n → Color) (limit : ℕ) (p : LayerScale)
    (settle : Multiset CoarseAtom → ℚ) (c : ℚ) (k : ℕ) (x : Fin (outCount t) → Fin k) : ℚ :=
  cutoffScore limit p settle c (List.ofFn (paint t (embedTier ∘ x)))

theorem evaluatedCut_on_filling {n : ℕ} (t : Fin n → Color) (limit : ℕ) (p q : LayerScale)
    (settle : Multiset CoarseAtom → ℚ) (c : ℚ) {k j : ℕ} (hk : k ≤ 256)
    (s : TierSubset k j) (r : OntoTiers (outCount t) j) :
    evaluatedCut t limit p settle c k (subsetParam s ∘ r.val) = evaluatedCut t limit q settle c j r.val := by
  let R := subsetRename s hk
  let x := embedTier ∘ r.val
  have hj := (subset_bound s).trans hk
  have hon (i : Fin (outCount t)) : x i ∈ R.support := by
    change (embedTier (r.val i)).val < j
    rw [embedTier_val hj]
    exact (r.val i).isLt
  have hx : R.apply ∘ x = embedTier ∘ (subsetParam s ∘ r.val) := by
    funext i
    have hi := hon i
    change (embedTier (r.val i)).val < j at hi
    change (if h : (embedTier (r.val i)).val < j then embedTier (subsetParam s ⟨(embedTier (r.val i)).val,h⟩) else 0) = _
    rw [dif_pos hi]
    have he : (⟨(embedTier (r.val i)).val,hi⟩ : Fin j) = r.val i := Fin.ext (embedTier_val hj _)
    rw [he]; rfl
  have he : (List.ofFn (paint t x)).map R.letter = List.ofFn (paint t (embedTier ∘ (subsetParam s ∘ r.val))) := by
    rw [List.map_ofFn,← hx]
    congr 1
    exact funext (paint_rename t R x)
  have h := cutoff_score_rename limit q p R settle c (List.ofFn (paint t x)) (fun a ha => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact paint_on t R x hon i)
  rw [he] at h
  exact h.symm

/-- Actual finite-horizon conditioned BF statistic: polynomial dependence
in the inverse number of available tiers, with the degree saving of one. -/
theorem conditioned_cutoff_degree {n : ℕ} (t : Fin n → Color) (limit : ℕ) (p : ℕ → LayerScale)
    (settle : Multiset CoarseAtom → ℚ) (c : ℚ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ outCount t-1 ∧ ∀ k : ℕ, 0 < k → k ≤ 256 →
      P.eval (1/(k:ℚ)) = (∑ x : Fin (outCount t) → Fin k, evaluatedCut t limit (p k) settle c k x)/(k:ℚ)^(outCount t) :=
  tier_assignment_polynomial (outCount t) 256 (fun k => evaluatedCut t limit (p k) settle c k)
    (fun j r => evaluatedCut t limit (p j) settle c j r.val)
    (fun k hk j s r => evaluatedCut_on_filling t limit (p k) (p j) settle c hk s r)

/-- Any fixed mixture of coarse words (in particular the six-letter
product weights) has degree at most the horizon minus one. -/
theorem mixed_cutoff_degree (n limit : ℕ) (p : ℕ → LayerScale)
    (settle : Multiset CoarseAtom → ℚ) (c : ℚ) (mass : (Fin n → Color) → ℚ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n-1 ∧ ∀ k : ℕ, 0 < k → k ≤ 256 →
      P.eval (1/(k:ℚ)) = ∑ t : Fin n → Color,
        mass t * ((∑ x : Fin (outCount t) → Fin k, evaluatedCut t limit (p k) settle c k x)/(k:ℚ)^(outCount t)) := by
  classical
  choose P hdeg heval using fun t : Fin n → Color => conditioned_cutoff_degree t limit p settle c
  let Q (t : Fin n → Color) := Polynomial.C (mass t) * P t
  have hbound (t : Fin n → Color) : (Q t).natDegree ≤ n-1 := by
    have hn : outCount t ≤ n := by
      unfold outCount
      exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin n)
    unfold Q
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,zero_add]
    exact (hdeg t).trans (Nat.sub_le_sub_right hn 1)
  have hs (T : Finset (Fin n → Color)) : (∑ t ∈ T, Q t).natDegree ≤ n-1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert t T hm ih =>
      rw [sum_insert hm]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (hbound t) ih)
  refine ⟨∑ t, Q t,hs _,fun k hk hK => ?_⟩
  have he (T : Finset (Fin n → Color)) : (∑ t ∈ T, Q t).eval (1/(k:ℚ)) = ∑ t ∈ T, (Q t).eval (1/(k:ℚ)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert t T hm ih => rw [sum_insert hm,sum_insert hm,Polynomial.eval_add,ih]
  rw [he]
  exact sum_congr rfl (fun t _ => by simp only [Q,Polynomial.eval_mul,Polynomial.eval_C,heval t k hk hK])

end
end BFAsymptotic.TierKey
