import BFAsymptotic.WarmSSInterface
import BFAsymptotic.WarmTripleGeometry

namespace BFAsymptotic.WarmSampling
open scoped Classical
open WarmTrials

noncomputable section

/-- Fixed pure-small rows of an offline packing. The embedding asserts
label, not size, disjointness, both within rows and across rows. -/
structure TripleRows (A : Type*) (size : A → ℝ) (reserved : A → Prop) (b : ℕ) where
  labels : Fin b × Fin 3 ↪ A
  order₁ : ∀ i, size (labels (i,0)) ≤ size (labels (i,1))
  order₂ : ∀ i, size (labels (i,1)) ≤ size (labels (i,2))
  cap : ∀ i, size (labels (i,0))+size (labels (i,1))+size (labels (i,2)) ≤ 1
  free : ∀ p, ¬ reserved (labels p)

variable {A : Type*} {size : A → ℝ} {reserved : A → Prop} {b : ℕ}

private def row (T : TripleRows A size reserved b) (i : Fin b) : Triple :=
  ⟨size (T.labels (i,0)),size (T.labels (i,1)),size (T.labels (i,2)),T.order₁ i,T.order₂ i,T.cap i⟩

private def col (T : TripleRows A size reserved b) (j : Fin 3) : Fin b ↪ A :=
  ⟨fun i => T.labels (i,j),fun _ _ h => congrArg Prod.fst (T.labels.injective h)⟩

/-- In particular an empty small-label stock has no triple rows. -/
theorem triple_rows_card [Fintype A] (T : TripleRows A size reserved b) : 3*b ≤ Fintype.card A := by
  have h := Fintype.card_le_of_injective _ T.labels.injective
  simpa [Fintype.card_prod,Nat.mul_comm] using h

private def supply (s : A → ℝ) (z : ℝ) [Fintype A] : Finset (A × A) :=
  Finset.univ.filter (fun p => s p.1+s p.2 ≤ 1-z)

private def demand (s : A → ℝ) (r : A → Prop) (z : ℝ) [Fintype A] : Finset A :=
  Finset.univ.filter (fun a => ¬ r a ∧ s a < z)

private theorem triple_small_threshold_count [Fintype A] (T : TripleRows A size reserved b)
    (z : ℝ) (hz : z ≤ 1/3) :
    6*b^2 ≤ (supply size z).card+2*Fintype.card A*(demand size reserved z).card := by
  let bad := Finset.univ.filter (fun i => 1-z < (row T i).mid+(row T i).hi)
  let edits := bad.map (col T 2)
  let fix (a : A) := if h : a ∈ edits then
    (row T (Classical.choose (Finset.mem_map.mp h))).lo else size a
  have hfix (i : Fin b) (j : Fin 3) : fix (T.labels (i,j)) = (row T i).repaired z j := by
    unfold fix
    by_cases h : T.labels (i,j) ∈ edits
    · rw [dif_pos h]
      have he := (Classical.choose_spec (Finset.mem_map.mp h)).2
      change T.labels (Classical.choose (Finset.mem_map.mp h),2) = T.labels (i,j) at he
      have hp := T.labels.injective he
      have hi : Classical.choose (Finset.mem_map.mp h) = i := congrArg Prod.fst hp
      have hj : j = 2 := (congrArg Prod.snd hp).symm
      have hh := (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_map.mp h)).1).2
      rw [hi] at hh
      subst j
      simpa only [Triple.repaired,if_pos hh] using congrArg (fun k => (row T k).lo) hi
    · rw [dif_neg h]
      fin_cases j
      · rfl
      · rfl
      · have hh : ¬ 1-z < (row T i).mid+(row T i).hi := by
          intro hh
          exact h (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩)
        simpa only [Triple.repaired,if_neg hh] using (show size (T.labels (i,2)) = (row T i).hi from rfl)
  have hd : edits.card ≤ (demand size reserved z).card := by
    rw [Finset.card_map,← Finset.card_map (s := bad) (col T 0)]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.free _,(row T i).changed_has_low z (Finset.mem_filter.mp hi).2⟩
  let F (q : Fin b × Fin b) := ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
    (fun p => (row T q.1).repaired z p.1+(row T q.2).repaired z p.2 ≤ 1-z))
  let G := (Finset.univ : Finset (Fin b × Fin b)).sigma F
  let into (q : (Fin b × Fin b) × (Fin 3 × Fin 3)) :=
    (T.labels (q.1.1,q.2.1),T.labels (q.1.2,q.2.2))
  have hi : G.card ≤ (supply fix z).card := by
    apply Finset.card_le_card_of_injOn (fun q => into (q.1,q.2))
    · intro q hq
      have hmem := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simpa only [into,hfix] using hmem
    · intro q _ t _ he
      have h₁ := T.labels.injective (congrArg Prod.fst he)
      have h₂ := T.labels.injective (congrArg Prod.snd he)
      have h₃ : q.1 = t.1 := Prod.ext (congrArg (fun p : Fin b × Fin 3 => p.1) h₁)
        (congrArg (fun p : Fin b × Fin 3 => p.1) h₂)
      have h₄ : q.2 = t.2 := Prod.ext (congrArg (fun p : Fin b × Fin 3 => p.2) h₁)
        (congrArg (fun p : Fin b × Fin 3 => p.2) h₂)
      exact Sigma.ext h₃ (heq_of_eq h₄)
  have hG : 6*b^2 ≤ G.card := by
    rw [Finset.card_sigma]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b × Fin b)))
      (fun (q : Fin b × Fin b) _ => repaired_cross_six (row T q.1) (row T q.2) z hz)
    simpa [F,Fintype.card_prod,pow_two,Nat.mul_comm] using hh
  let exc₁ := edits ×ˢ (Finset.univ : Finset A)
  let exc₂ := (Finset.univ : Finset A) ×ˢ edits
  have hsub : supply fix z ⊆ supply size z ∪ (exc₁ ∪ exc₂) := by
    intro p hp
    by_cases h₁ : p.1 ∈ edits
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h₁,Finset.mem_univ _⟩))
    by_cases h₂ : p.2 ∈ edits
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,h₂⟩))
    have hh := (Finset.mem_filter.mp hp).2
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [fix,h₁,h₂] using hh⟩)
  have hsum := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  simp only [exc₁,exc₂,Finset.card_product,Finset.card_univ] at hsum
  have he : (supply size z).card+(edits.card*Fintype.card A+Fintype.card A*edits.card) =
      (supply size z).card+2*Fintype.card A*edits.card := by ring
  exact hG.trans (hi.trans (hsum.trans (by rw [he]; gcongr)))

private theorem triple_large_threshold_count [Fintype A] (T : TripleRows A size reserved b)
    (z : ℝ) (hz : 1/3 < z) : b ≤ (demand size reserved z).card := by
  let lows := Finset.univ.map (col T 0)
  have h : lows ⊆ demand size reserved z := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,T.free _,by
      change size (T.labels (i,0)) < z
      linarith only [T.order₁ i,T.order₂ i,T.cap i,hz]⟩
  simpa [lows] using Finset.card_le_card h

/-- U1-SS-COEFFICIENT, threshold-by-threshold. Draws are ordered pairs
from the entire small-label stock (including reserved labels); repeated
row and repeated label draws are allowed. Supply has `≤`, demand `<`. -/
theorem triple_profile_lower [Fintype A] (hA : 0 < Fintype.card A)
    (T : TripleRows A size reserved b) (z : ℝ) :
    6*((b:ℝ)/Fintype.card A)^2 ≤ ssProfile size reserved z := by
  let s := (Fintype.card A:ℝ)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hA
  have hb : 0 ≤ (b:ℝ)/s := div_nonneg (by positivity) hs.le
  have hr : (b:ℝ)/s ≤ 1/3 := by
    have h : 3*(b:ℝ) ≤ s := by dsimp [s]; exact_mod_cast triple_rows_card T
    apply (div_le_iff₀ hs).2
    linarith only [h]
  have he : ssProfile size reserved z = ((supply size z).card:ℝ)/s^2+2*((demand size reserved z).card:ℝ)/s := by
    unfold ssProfile populationFraction
    simp only [Fintype.card_prod,Nat.cast_mul,pow_two]
    have he' : (fun q : A × A => z ≤ pairRoom size q) = (fun q => size q.1+size q.2 ≤ 1-z) := by
      funext q
      apply propext
      unfold pairRoom
      constructor <;> intro h <;> linarith only [h]
    rw [he']
    simp only [supply,demand,s]
    ring_nf
    congr 2
    apply congrArg (fun (S : Finset A) => (↑(Fintype.card A):ℝ)⁻¹ * (S.card:ℝ))
    ext a
    simp
  rw [he]
  change 6*((b:ℝ)/s)^2 ≤ _
  by_cases hz : z ≤ 1/3
  · have h : 6*(b:ℝ)^2 ≤ ((supply size z).card:ℝ)+2*s*((demand size reserved z).card:ℝ) := by
      dsimp [s]
      exact_mod_cast triple_small_threshold_count T z hz
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hs)).mp
    field_simp [hs.ne']
    nlinarith only [h]
  · have h := triple_large_threshold_count T z (lt_of_not_ge hz)
    have hh : (b:ℝ)/s ≤ ((demand size reserved z).card:ℝ)/s := div_le_div_of_nonneg_right (by exact_mod_cast h) hs.le
    let y := (b:ℝ)/s
    have h₁ : y*y ≤ y*(1/3:ℝ) := mul_le_mul_of_nonneg_left hr hb
    have h₂ : 0 ≤ ((supply size z).card:ℝ)/s^2 := by positivity
    change y ≤ _ at hh
    change 6*y^2 ≤ _
    calc
      6*y^2 ≤ 2*y := by rw [pow_two]; linarith only [h₁]
      _ ≤ 2*(((demand size reserved z).card:ℝ)/s) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ _ := by rw [mul_div_assoc]; exact le_add_of_nonneg_left h₂

/-- The repair lower bound for the original (clipped) coefficient. In
the empty-stock case `triple_rows_card` gives `b = 0`, and no probability
normalization is needed for the zero-small-items branch. -/
theorem triple_kappa_lower [Fintype A] (hA : 0 < Fintype.card A)
    (T : TripleRows A size reserved b) : 6*((b:ℝ)/Fintype.card A)^2 ≤ ssKappa size reserved := by
  have hs : 0 < (Fintype.card A:ℝ) := by exact_mod_cast hA
  have hb : 0 ≤ (b:ℝ)/Fintype.card A := div_nonneg (by positivity) hs.le
  have h : 3*(b:ℝ) ≤ Fintype.card A := by exact_mod_cast triple_rows_card T
  have hh : (b:ℝ)/Fintype.card A ≤ 1/3 := (div_le_iff₀ hs).2 (by linarith only [h])
  unfold ssKappa
  apply le_min
  · nlinarith only [mul_le_mul_of_nonneg_left hh hb,hh]
  · letI : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
    exact le_ciInf (fun z => triple_profile_lower hA T z.val)

end
end BFAsymptotic.WarmSampling
