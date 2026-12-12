import BFAsymptotic.FullPacking
import BFAsymptotic.WordWeights
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BFAsymptotic
open BFShared
noncomputable section

/-- The two inner templates are replicated 256 times per batch each.
Outer templates carry a tier and five copies per tier per batch. -/
abbrev FourBox (m : ℕ) := Fin m × Fin 2 × Fin 256
abbrev ThreeBox (m : ℕ) := Fin m × Fin 256 × Fin 5
abbrev ReplicaBox (m : ℕ) := FourBox m ⊕ ThreeBox m
abbrev ReplicaSlot (m : ℕ) := (FourBox m × Fin 4) ⊕ (ThreeBox m × Fin 3)

private theorem box_card (m : ℕ) : Fintype.card (ReplicaBox m) = 1792 * m := by
  simp only [ReplicaBox, FourBox, ThreeBox, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  omega

private theorem slot_card (m : ℕ) : Fintype.card (ReplicaSlot m) = 5888 * m := by
  simp only [ReplicaSlot, FourBox, ThreeBox, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  omega

def slotLabels (m : ℕ) : ReplicaSlot m ≃ Fin (5888*m) := Fintype.equivFinOfCardEq (slot_card m)
def boxLabels (m : ℕ) : ReplicaBox m ≃ Fin (1792*m) := Fintype.equivFinOfCardEq (box_card m)

def tierOffset (i : ℕ) : ℝ := 32 * (3 : ℝ)^i

def replicaQ : ℝ := 5*tierOffset 255+5

def fourNumerator (t : Fin 2) (i : Fin 4) : ℝ :=
  if i.val = 0 then replicaQ + 3*((t.val : ℝ) + 1) else replicaQ - ((t.val : ℝ) + 1)

def threeNumerator (a : Fin 256) (i : Fin 3) : ℝ :=
  if i.val = 0 then 2*replicaQ - 2*tierOffset a.val else replicaQ + tierOffset a.val

def replicaSize {m : ℕ} : ReplicaSlot m → ℝ
  | .inl (b,i) => fourNumerator b.2.1 i / (4*replicaQ)
  | .inr (b,i) => threeNumerator b.2.1 i / (4*replicaQ)

def replicaRow {m : ℕ} : ReplicaSlot m → ReplicaBox m
  | .inl (b,_) => .inl b
  | .inr (b,_) => .inr b

private theorem offset_bounds (i : Fin 256) : 0 ≤ tierOffset i.val ∧ tierOffset i.val ≤ tierOffset 255 := by
  unfold tierOffset
  constructor
  · positivity
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) (by have hi := i.isLt; omega)

private theorem replicaQ_ge : 5 ≤ replicaQ := by
  unfold replicaQ tierOffset
  have h : 0 ≤ (3 : ℝ)^255 := by positivity
  linarith

private theorem replicaSize_bounds {m : ℕ} (s : ReplicaSlot m) : 0 < replicaSize s ∧ replicaSize s ≤ 1 := by
  have hQ := replicaQ_ge
  have hc : 0 < 4*replicaQ := by linarith
  rcases s with ⟨b,i⟩ | ⟨b,i⟩
  · simp only [replicaSize, fourNumerator]
    have ht0 : 0 ≤ (b.2.1.val : ℝ) := Nat.cast_nonneg _
    have ht1 : (b.2.1.val : ℝ) ≤ 1 := by
      exact_mod_cast (show b.2.1.val ≤ 1 by have ht := b.2.1.isLt; omega)
    split <;> constructor
    · apply div_pos _ hc; linarith
    · apply (div_le_iff₀ hc).2; linarith
    · apply div_pos _ hc; linarith
    · apply (div_le_iff₀ hc).2; linarith
  · simp only [replicaSize, threeNumerator]
    obtain ⟨ha0, ham⟩ := offset_bounds b.2.1
    have hQ' : replicaQ = 5*tierOffset 255+5 := rfl
    split <;> constructor
    · apply div_pos _ hc; linarith
    · apply (div_le_iff₀ hc).2; linarith
    · apply div_pos _ hc; linarith
    · apply (div_le_iff₀ hc).2; linarith

/-- L1: the same finite batch is copied `m` times; the label index remains
`Fin I.n` as in BFShared. Probabilities are not part of this instance. -/
def replicaInput (m : ℕ) (hm : 0 < m) : Instance where
  n := 5888*m
  n_pos := Nat.mul_pos (by decide) hm
  size i := replicaSize ((slotLabels m).symm i)
  size_pos i := (replicaSize_bounds ((slotLabels m).symm i)).1
  size_le_one i := (replicaSize_bounds ((slotLabels m).symm i)).2

private theorem four_sum (t : Fin 2) : ∑ j : Fin 4, fourNumerator t j / (4*replicaQ) = 1 := by
  have hc : 4*replicaQ ≠ 0 := by have h := replicaQ_ge; linarith
  rw [Fin.sum_univ_succ]
  simp only [fourNumerator, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, if_true, if_false]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rw [← add_div, ← add_div, ← add_div]
  apply (div_eq_iff hc).2
  ring

private theorem three_sum (a : Fin 256) : ∑ j : Fin 3, threeNumerator a j / (4*replicaQ) = 1 := by
  have hc : 4*replicaQ ≠ 0 := by have h := replicaQ_ge; linarith
  rw [Fin.sum_univ_succ]
  simp only [threeNumerator, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, if_true, if_false]
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  rw [← add_div, ← add_div]
  apply (div_eq_iff hc).2
  ring

private theorem sum_slots_in_row {m : ℕ} (r : ReplicaBox m) :
    ∑ s : ReplicaSlot m, (if replicaRow s = r then replicaSize s else 0) = 1 := by
  classical
  cases r with
  | inl b =>
    rw [Fintype.sum_sum_type]
    simp only [replicaRow, replicaSize, Sum.inl.injEq, Sum.inr_ne_inl, if_false,
      Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
      (four_sum b.2.1 : (∑ j : Fin 4, fourNumerator b.2.1 j / (4*replicaQ)) = 1)
  | inr b =>
    rw [Fintype.sum_sum_type]
    simp only [replicaRow, replicaSize, Sum.inr.injEq, Sum.inl_ne_inr, if_false,
      Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
      (three_sum b.2.1 : (∑ j : Fin 3, threeNumerator b.2.1 j / (4*replicaQ)) = 1)

/-- L2: the shared OPT has the claimed exact value for every positive
replication count, with no optimization oracle or finite sample. -/
theorem replica_opt (m : ℕ) (hm : 0 < m) : opt (replicaInput m hm) = 1792*m := by
  classical
  let I := replicaInput m hm
  let f : Label I → Fin (1792*m) := fun i => boxLabels m (replicaRow ((slotLabels m).symm i))
  refine opt_eq_of_exact_fill I _ f (fun j => ?_)
  unfold rowLoad
  rw [Finset.sum_filter]
  let r := (boxLabels m).symm j
  let g : Label I → ℝ := fun i => if f i = j then I.size i else 0
  change ∑ i : Fin (5888*m), g i = 1
  apply ((slotLabels m).sum_comp g).symm.trans
  have hg (s : ReplicaSlot m) : g (slotLabels m s) = if replicaRow s = r then replicaSize s else 0 := by
    simp only [g, f, I, replicaInput, Equiv.symm_apply_apply]
    have he : (boxLabels m) (replicaRow s) = j ↔ replicaRow s = r := by
      constructor
      · intro h
        exact (boxLabels m).injective (h.trans ((boxLabels m).apply_symm_apply j).symm)
      · intro h
        rw [h]; exact (boxLabels m).apply_symm_apply j
    simp only [he]
  simp only [hg]
  exact sum_slots_in_row r

/-- The type flag is true for the one exceptional slot of each template:
inner high item on the left, outer large item on the right. -/
abbrev ReplicaType := (Fin 2 × Bool) ⊕ (Fin 256 × Bool)

def slotType {m : ℕ} : ReplicaSlot m → ReplicaType
  | .inl (b,i) => .inl (b.2.1, decide (i.val = 0))
  | .inr (b,i) => .inr (b.2.1, decide (i.val = 0))

def numeratorOfType : ReplicaType → ℝ
  | .inl (t,true) => replicaQ + 3*((t.val : ℝ) + 1)
  | .inl (t,false) => replicaQ - ((t.val : ℝ) + 1)
  | .inr (i,true) => 2*replicaQ - 2*tierOffset i.val
  | .inr (i,false) => replicaQ + tierOffset i.val

def sizeOfType (a : ReplicaType) : ℝ := numeratorOfType a / (4*replicaQ)

def batchWeight : ReplicaType → ℕ
  | .inl (_,true) => 256
  | .inl (_,false) => 768
  | .inr (_,true) => 5
  | .inr (_,false) => 10

/-- Frequency vector used by the iid witness. No iid law is asserted here. -/
def replicaProb (a : ReplicaType) : ℝ := (batchWeight a : ℝ) / 5888

def replicaTypeAt (m : ℕ) (i : Fin (5888*m)) : ReplicaType := slotType ((slotLabels m).symm i)

theorem replica_size_of_type (m : ℕ) (hm : 0 < m) (i : Label (replicaInput m hm)) :
    (replicaInput m hm).size i = sizeOfType (replicaTypeAt m i) := by
  change replicaSize ((slotLabels m).symm i) = sizeOfType (slotType ((slotLabels m).symm i))
  rcases (slotLabels m).symm i with ⟨b,j⟩ | ⟨b,j⟩ <;>
    by_cases hj : j.val = 0 <;> simp [replicaSize, slotType, fourNumerator, threeNumerator, sizeOfType, numeratorOfType, hj]

private theorem typed_tally {C A M X : Type*} [Fintype C] [Fintype A] [Fintype M] [Fintype X]
    [DecidableEq A] (a : A) (b : Bool) (flag : X → Bool) :
    (∑ z : (C × A × M) × X, if (z.1.2.1, flag z.2) = (a,b) then (1 : ℕ) else 0) =
      Fintype.card C * Fintype.card M * ∑ i : X, if flag i = b then (1 : ℕ) else 0 := by
  classical
  let v := ∑ i : X, if flag i = b then (1 : ℕ) else 0
  rw [Fintype.sum_prod_type]
  have h (u : C × A × M) :
      (∑ z : X, if (u.2.1, flag z) = (a,b) then (1 : ℕ) else 0) = if u.2.1 = a then v else 0 := by
    by_cases h : u.2.1 = a <;> simp [h, v]
  simp only [h]
  rw [Fintype.sum_prod_type]
  have g (c : C) :
      (∑ z : A × M, if (c,z).2.1 = a then v else 0) = Fintype.card M * v := by
    rw [Fintype.sum_prod_type]
    have hinner (a' : A) : (∑ _ : M, if a' = a then v else 0) =
        (if a' = a then Fintype.card M * v else 0) := by
      by_cases hEq : a' = a <;> simp [hEq]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc
    _ = ∑ _ : C, Fintype.card M * v := Finset.sum_congr rfl (fun c _ => g c)
    _ = _ := by simp [v, Nat.mul_assoc]

private theorem flag_tally_four (b : Bool) :
    (∑ j : Fin 4, if decide (j.val = 0) = b then (1 : ℕ) else 0) = if b then 1 else 3 := by
  cases b <;> norm_num [Fin.sum_univ_succ]

private theorem flag_tally_three (b : Bool) :
    (∑ j : Fin 3, if decide (j.val = 0) = b then (1 : ℕ) else 0) = if b then 1 else 2 := by
  cases b <;> norm_num [Fin.sum_univ_succ]

private theorem slot_count_by_type (m : ℕ) (a : ReplicaType) :
    (∑ s : ReplicaSlot m, if slotType s = a then (1 : ℕ) else 0) = m * batchWeight a := by
  classical
  cases a with
  | inl p =>
    rcases p with ⟨t,b⟩
    rw [Fintype.sum_sum_type]
    simp only [slotType, Sum.inl.injEq, Sum.inr_ne_inl, if_false, Finset.sum_const_zero, add_zero]
    rw [typed_tally t b (fun j : Fin 4 => decide (j.val = 0)), flag_tally_four]
    cases b <;> simp [batchWeight, Nat.mul_assoc]
  | inr p =>
    rcases p with ⟨t,b⟩
    rw [Fintype.sum_sum_type]
    simp only [slotType, Sum.inr.injEq, Sum.inl_ne_inr, if_false, Finset.sum_const_zero, zero_add]
    rw [typed_tally t b (fun j : Fin 3 => decide (j.val = 0)), flag_tally_three]
    cases b <;> simp [batchWeight, Nat.mul_assoc]

/-- L1-COUNTS: every positive replication uses the prescribed multiplicities. -/
theorem replica_label_type_count (m : ℕ) (a : ReplicaType) :
    (∑ j : Fin (5888*m), if replicaTypeAt m j = a then (1 : ℕ) else 0) = m * batchWeight a := by
  classical
  let f (j : Fin (5888*m)) : ℕ := if replicaTypeAt m j = a then 1 else 0
  change (∑ j, f j) = _
  apply ((slotLabels m).sum_comp f).symm.trans
  simpa only [f, replicaTypeAt, Equiv.symm_apply_apply] using slot_count_by_type m a

theorem replica_type_card : Fintype.card ReplicaType = 516 := by
  simp

private theorem tierOffset_strict : StrictMono tierOffset := by
  intro i j hij
  unfold tierOffset
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hij) (by norm_num)

private theorem offset_at_least (i : Fin 256) : 32 ≤ tierOffset i.val := by
  have h := tierOffset_strict.monotone (Nat.zero_le i.val)
  simpa [tierOffset] using h

private theorem small_tier_bound (i : Fin 2) : (i.val : ℝ) ≤ 1 := by
  exact_mod_cast (show i.val ≤ 1 by have h := i.isLt; omega)

private theorem inner_below_outer (a : Fin 2 × Bool) (b : Fin 256 × Bool) :
    numeratorOfType (.inl a) < numeratorOfType (.inr b) := by
  rcases a with ⟨t,bt⟩
  rcases b with ⟨i,bi⟩
  have h1 := small_tier_bound t
  have h0 : 0 ≤ (t.val : ℝ) := Nat.cast_nonneg _
  have hm := (offset_bounds i).2
  have h32 := offset_at_least i
  have hQ : replicaQ = 5*tierOffset 255 + 5 := rfl
  cases bt <;> cases bi <;> simp only [numeratorOfType] <;> linarith only [h0,h1,hm,h32,hQ]

/-- The 516 types are also 516 distinct sizes. -/
theorem replica_size_injective : Function.Injective sizeOfType := by
  have hc : 4*replicaQ ≠ 0 := by have h := replicaQ_ge; linarith
  have num : Function.Injective numeratorOfType := by
    intro a b h
    rcases a with ⟨u,bu⟩ | ⟨u,bu⟩ <;> rcases b with ⟨v,bv⟩ | ⟨v,bv⟩
    · have hu : 0 ≤ (u.val : ℝ) := Nat.cast_nonneg _
      have hv : 0 ≤ (v.val : ℝ) := Nat.cast_nonneg _
      cases bu <;> cases bv <;> simp only [numeratorOfType] at h
      all_goals
        first | (exfalso; linarith only [hu,hv,h]) |
          (have hr : (u.val : ℝ) = (v.val : ℝ) := by linarith only [h]
           have he : u = v := Fin.ext (by exact_mod_cast hr)
           subst v; rfl)
    · exact False.elim ((inner_below_outer (u,bu) (v,bv)).ne h)
    · exact False.elim ((inner_below_outer (v,bv) (u,bu)).ne h.symm)
    · have hu := (offset_bounds u).2
      have hv := (offset_bounds v).2
      have h0 := (offset_bounds u).1
      have hQ : replicaQ = 5*tierOffset 255 + 5 := rfl
      cases bu <;> cases bv <;> simp only [numeratorOfType] at h
      all_goals
        first | (exfalso; linarith only [h0,hu,hv,hQ,h]) |
          (have hr : tierOffset u.val = tierOffset v.val := by linarith only [h]
           have he : u = v := Fin.ext (tierOffset_strict.injective hr)
           subst v; rfl)
  intro a b h
  apply num
  exact (div_left_inj' hc).mp h

/-- The finite type probabilities are positive and sum to one. -/
theorem replica_prob_mass : (∀ a, 0 < replicaProb a) ∧ (∑ a, replicaProb a) = 1 := by
  classical
  have sumBool (f : Bool → ℕ) : ∑ b, f b = f false + f true := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    simp
  have hn : (∑ a, batchWeight a) = 5888 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type (fun z : Fin 256 × Bool => batchWeight (.inr z))]
    norm_num [sumBool, batchWeight, Finset.sum_const]
  constructor
  · intro a
    cases a with
    | inl q => rcases q with ⟨i,b⟩; cases b <;> norm_num [replicaProb, batchWeight]
    | inr q => rcases q with ⟨i,b⟩; cases b <;> norm_num [replicaProb, batchWeight]
  · unfold replicaProb
    have recast (S : Finset ReplicaType) :
        (∑ a ∈ S, (batchWeight a : ℝ)/5888) = ((∑ a ∈ S, batchWeight a : ℕ) : ℝ)/5888 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih => simp only [Finset.sum_insert ha, ih, Nat.cast_add, add_div]
    rw [recast Finset.univ, hn]
    norm_num

theorem replica_type_exact_mean (m : ℕ) (a : ReplicaType) :
    ((∑ j : Fin (5888*m), if replicaTypeAt m j = a then (1 : ℕ) else 0 : ℕ) : ℝ) =
      ((5888*m : ℕ) : ℝ) * replicaProb a := by
  rw [replica_label_type_count, replicaProb]
  push_cast
  ring

/-- L1-PROD: all finite iid observation lengths use the same full-support
probability vector. This does not yet construct regenerative stopping times. -/
theorem replica_iid_word_mass (n : ℕ) :
    (∀ w : Fin n → ReplicaType, 0 ≤ wordWeight replicaProb w) ∧
      (∑ w : Fin n → ReplicaType, wordWeight replicaProb w) = 1 := by
  refine ⟨fun w => Finset.prod_nonneg (fun j _ => (replica_prob_mass.1 (w j)).le), ?_⟩
  unfold wordWeight
  rw [← Fintype.sum_pow, replica_prob_mass.2, one_pow]

end
end BFAsymptotic
