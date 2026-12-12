import BFAsymptotic.BellmanPotential
import BFAsymptotic.ReferenceReturnLaw

namespace BFAsymptotic.Bellman
open CycleLaw BFShared LiveLayerBox

noncomputable section
variable {D : Data} (V : Valid D)

/-- Actual closed boxes are never removed from the real state. -/
theorem closed_iff (V : Valid D) (s : State D) : ClosedPrefix s.physical.full (minItem replicaScale) ↔ s.index = 0 := by
  classical
  rw [← s.empty_iff V]
  have hf : activeLoads (minItem replicaScale) s.physical.full = [] ↔ s.physical.view = [] := by
    rw [s.physical.projection]; simp [ReplicaLift.view]
  rw [← hf]
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have ⟨ha,hfit⟩ := List.mem_filter.mp ha
    exact (not_le_of_gt (h a ha)) (of_decide_eq_true hfit)
  · intro h a ha
    by_contra! hfit
    have he : a ∈ activeLoads (minItem replicaScale) s.physical.full := List.mem_filter.mpr ⟨ha,decide_eq_true hfit⟩
    simp [h] at he

theorem fold_shared (s : State D) (w : List ReplicaType) :
    (w.foldl (State.next V) s).physical.full = runFrom s.physical.full (w.map sizeOfType) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (s.next V a)

def listExit {A X : Type*} (step : X → A → X) (go : X → Prop) : X → List A → ℕ
  | _, [] => 0
  | s, a::w => @ite ℕ (go s) (Classical.propDecidable _) (1+listExit step go (step s a) w) 0

lemma listExit_correct {A X : Type*} (step : X → A → X) (go : X → Prop) (w : List A) (s : X) (k : ℕ)
    (hk : k ≤ w.length) (hg : ∀ i < k, go ((w.take i).foldl step s))
    (hs : k < w.length → ¬ go ((w.take k).foldl step s)) : listExit step go s w = k := by
  induction w generalizing k s with
  | nil => simpa [listExit] using (Nat.eq_zero_of_le_zero hk).symm
  | cons a w ih =>
    cases k with
    | zero => simpa [listExit] using hs (by simp)
    | succ k =>
      have hn := hg 0 (Nat.zero_lt_succ _)
      simp only [List.take_zero,List.foldl_nil] at hn
      rw [listExit,if_pos hn]
      have hi : listExit step go (step s a) w = k := by
        apply ih _ _ (Nat.le_of_succ_le_succ hk)
        · intro i hi; exact hg (i+1) (Nat.succ_lt_succ hi)
        · intro hi; exact hs (Nat.succ_lt_succ hi)
      rw [hi,Nat.add_comm]

lemma truncatedExit_list {A X : Type*} (step : X → A → X) (go : X → Prop)
    (n : ℕ) (w : Fin n → A) (s : X) :
    truncatedExit step go n s w = listExit step go s (List.ofFn w) := by
  induction n generalizing s with
  | zero => simp [truncatedExit,listExit]
  | succ n ih => rw [List.ofFn_succ, truncatedExit,listExit,ih]; rfl

def positiveCut : (n : ℕ) → (Fin n → ReplicaType) → ℕ
  | 0, _ => 0
  | n+1, w => 1+truncatedExit (State.next V) (fun s => s.index ≠ 0) n
    ((State.start D V).next V (w 0)) (Fin.tail w)

private theorem positiveCut_eq (n : ℕ) (w : Fin n → ReplicaType) (k : ℕ) (hk : k ≤ n)
    (hk0 : 0 < n → 0 < k)
    (hg : ∀ i, 0 < i → i < k → ¬ ClosedPrefix (runFrom [] (((List.ofFn w).take i).map sizeOfType)) (minItem replicaScale))
    (hs : k < n → ClosedPrefix (runFrom [] (((List.ofFn w).take k).map sizeOfType)) (minItem replicaScale)) :
    positiveCut V n w = k := by
  cases n with
  | zero => exact (Nat.eq_zero_of_le_zero hk).symm
  | succ n =>
    cases k with
    | zero => exact False.elim ((hk0 (Nat.zero_lt_succ _)).false)
    | succ k =>
      rw [positiveCut,truncatedExit_list]
      let x := (State.start D V).next V (w 0)
      have hcorrect : listExit (State.next V) (fun s => s.index ≠ 0) x (List.ofFn (Fin.tail w)) = k := by
        apply listExit_correct _ _ _ _ _ (by simpa using Nat.le_of_succ_le_succ hk)
        · intro i hi hbad
          apply hg (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi)
          rw [List.ofFn_succ, List.take_succ_cons]
          have he := (closed_iff V _).mpr hbad
          rw [fold_shared V] at he
          exact he
        · intro hi hnot
          apply hnot
          apply (closed_iff V _).mp
          rw [fold_shared V]
          have h := hs (Nat.succ_lt_succ (by simpa using hi))
          rwa [List.ofFn_succ, List.take_succ_cons] at h
      rw [hcorrect,Nat.add_comm]

theorem positiveCut_of_prefix {n : ℕ} (w : Fin n → ReplicaType)
    (u : ReturnWord sizeOfType (minItem replicaScale)) (hu : u.val <+: List.ofFn w) :
    positiveCut V n w = u.val.length := by
  have he : (List.ofFn w).take u.val.length = u.val := by
    obtain ⟨tail, ht⟩ := hu
    rw [← ht, List.take_append_of_le_length le_rfl, List.take_length]
  have hi (i : ℕ) (hi : i ≤ u.val.length) : (List.ofFn w).take i = u.val.take i := by
    rw [← he, List.take_take, min_eq_left hi]
  apply positiveCut_eq V _ _ _ (by simpa using hu.length_le) (fun _ => List.length_pos_iff.mpr u.property.1)
  · intro i hi0 hilt
    rw [hi i hilt.le]
    exact u.property.2.2 i hi0 hilt
  · intro _
    rw [he]
    exact u.property.2.1

private theorem no_earlier_closed {n : ℕ} {w : Fin n → ReplicaType}
    (h : NoObservedReturn sizeOfType (minItem replicaScale) w) :
    ∀ i, 0 < i → i ≤ n → ¬ ClosedPrefix (runFrom [] (((List.ofFn w).take i).map sizeOfType)) (minItem replicaScale) := by
  intro i hi hn hc
  let P (j : ℕ) := 0 < j ∧ j ≤ n ∧ ClosedPrefix (runFrom [] (((List.ofFn w).take j).map sizeOfType)) (minItem replicaScale)
  have hx : ∃ j, P j := ⟨i,hi,hn,hc⟩
  classical
  let k := Nat.find hx
  have hk : P k := Nat.find_spec hx
  have hlen : ((List.ofFn w).take k).length = k := by simp [Nat.min_eq_left hk.2.1]
  refine h ⟨⟨(List.ofFn w).take k, ?_⟩, List.take_prefix _ _⟩
  refine ⟨List.length_pos_iff.mp (hlen.symm ▸ hk.1),hk.2.2, ?_⟩
  intro j hj hjlt hjc
  rw [hlen] at hjlt
  have hp : P j := ⟨hj,hjlt.le.trans hk.2.1,by rwa [List.take_take,min_eq_left hjlt.le] at hjc⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' hx hp)) hjlt

theorem positiveCut_of_no_return {n : ℕ} (w : Fin n → ReplicaType)
    (hn : NoObservedReturn sizeOfType (minItem replicaScale) w) : positiveCut V n w = n :=
  positiveCut_eq V n w n le_rfl id (fun i hi hlt => no_earlier_closed hn i hi hlt.le) (fun h => False.elim (Nat.lt_irrefl _ h))

private theorem average_cons_scaled {A : Type*} [Fintype A] (p : CycleLaw A) (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ) (u : ℝ) (g : A → (Fin n → A) → ℝ)
    (he : ∀ a w, f (Fin.cons a w) = u*g a w) :
    (p.iid (n+1)).average f = u*p.average (fun a => (p.iid n).average (g a)) := by
  classical
  rw [iid_average_succ p n f (∑ w, |f w|) (fun w => Finset.single_le_sum (fun v _ => abs_nonneg (f v)) (Finset.mem_univ w))]
  simp_rw [he]
  unfold average
  simp_rw [mul_left_comm ((p.iid n).weight _) u,tsum_mul_left,mul_left_comm (p.weight _) u,tsum_mul_left]

theorem positive_cut_moment (n : ℕ) :
    (replicaLetterLaw.iid n).average (fun w => (factor : ℝ)^positiveCut V n w) ≤ (startBound : ℝ) := by
  cases n with
  | zero => rw [show (fun w : Fin 0 → ReplicaType => (factor : ℝ)^positiveCut V 0 w) = fun _ => 1 from rfl, average_const]; norm_num
  | succ n =>
    rw [average_cons_scaled _ n _ (factor : ℝ) (fun a w => (factor : ℝ)^
      truncatedExit (State.next V) (fun s => s.index ≠ 0) n ((State.start D V).next V a) w)
      (fun a w => by rw [positiveCut,Fin.cons_zero,Fin.tail_cons,pow_add,pow_one])]
    have hb (a : ReplicaType) := truncated_exit_moment_le replicaLetterLaw (State.next V) (fun s => s.index ≠ 0)
      (factor : ℝ) (by norm_num) State.H (State.one_le_H V) (State.exp_step V) n ((State.start D V).next V a)
    exact (mul_le_mul_of_nonneg_left (replicaLetterLaw.average_le hb Summable.of_finite Summable.of_finite) (by norm_num)).trans (State.exp_start V)

theorem complete_reference_moment {D : Data} (V : Valid D) :
    ∃ q : CycleLaw (ReturnWord sizeOfType (minItem replicaScale)),
      (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      Summable (fun u => q.weight u * (101/100 : ℝ)^u.val.length) ∧
      q.average (fun u => (101/100 : ℝ)^u.val.length) ≤ 12227752759/11500000000 := by
  have h := complete_return_of_truncated_moment replicaLetterLaw sizeOfType (minItem replicaScale)
    (factor : ℝ) (startBound : ℝ) (by norm_num) (positiveCut V) (fun _ => positiveCut_of_prefix V)
    (fun _ => positiveCut_of_no_return V) (positive_cut_moment V)
  norm_num at h ⊢
  exact h

end
end BFAsymptotic.Bellman
