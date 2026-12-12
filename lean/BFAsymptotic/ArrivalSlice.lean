import BFAsymptotic.RenewalTail
import BFAsymptotic.CycleCylinder

namespace BFAsymptotic
open BFShared

/-- Concatenate the actual input words of the complete cycles. -/
def concatCycles {A : Type*} {size : A → ℝ} {minimum : ℝ} {m : ℕ}
    (w : Fin m → ReturnWord size minimum) : List A := (List.ofFn fun i => (w i).val).flatten

noncomputable def returnTime {A : Type*} {size : A → ℝ} {minimum : ℝ}
    (u : ReturnWord size minimum) : ℝ := u.val.length

noncomputable def returnGain {A : Type*} {size : A → ℝ} {minimum : ℝ}
    (u : ReturnWord size minimum) : ℝ := (runFrom [] (u.val.map size)).length

noncomputable def observeCycles {A : Type*} {size : A → ℝ} {minimum : ℝ} (n : ℕ)
    (w : Fin (n+1) → ReturnWord size minimum) : ℝ :=
  (runFrom [] (((concatCycles w).take n).map size)).length

theorem shared_run_length_le (s : BFShared.State) (xs : List ℝ) :
    (runFrom s xs).length ≤ s.length + xs.length := by
  induction xs generalizing s with
  | nil => simp [runFrom]
  | cons x xs ih =>
    change (runFrom (step s x) xs).length ≤ s.length + (x::xs).length
    have h : (step s x).length ≤ s.length + 1 := by
      cases ht : target s x <;> simp [step, ht]
    have h' := ih (step s x)
    simp only [List.length_cons]
    omega

theorem return_time_one_le {A : Type*} {size : A → ℝ} {minimum : ℝ} (u : ReturnWord size minimum) :
    1 ≤ returnTime u := by
  unfold returnTime
  exact_mod_cast (List.length_pos_iff.mpr u.property.1)

theorem return_gain_bounds {A : Type*} {size : A → ℝ} {minimum : ℝ} (u : ReturnWord size minimum) :
    0 ≤ returnGain u ∧ returnGain u ≤ returnTime u := by
  refine ⟨by simp [returnGain], ?_⟩
  unfold returnGain returnTime
  exact_mod_cast (show (runFrom [] (u.val.map size)).length ≤ u.val.length by simpa using shared_run_length_le [] (u.val.map size))

private theorem concat_length_ge {A : Type*} {size : A → ℝ} {minimum : ℝ}
    (us : List (ReturnWord size minimum)) : us.length ≤ (us.map Subtype.val).flatten.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have hu : 0 < u.val.length := List.length_pos_iff.mpr u.property.1
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
    omega

theorem concat_cycles_length_ge {A : Type*} {size : A → ℝ} {minimum : ℝ} {m : ℕ}
    (w : Fin m → ReturnWord size minimum) : m ≤ (concatCycles w).length := by
  simpa only [List.length_ofFn, List.map_ofFn] using concat_length_ge (List.ofFn w)

/-- Cut a list of completed words by arrival position, not by the number of
cycles. At an exact cycle endpoint, the following residual has length zero. -/
private theorem find_arrival_cut {A : Type*} {size : A → ℝ} {minimum : ℝ}
    (us : List (ReturnWord size minimum)) (n : ℕ) (hn : n < (us.map Subtype.val).flatten.length) :
    ∃ (k : Fin us.length) (t : ℕ),
      n = (((us.take k.val).map Subtype.val).flatten).length + t ∧
      t < (us.get k).val.length ∧
      ((us.map Subtype.val).flatten).take n =
        ((us.take k.val).map Subtype.val).flatten ++ (us.get k).val.take t := by
  induction us generalizing n with
  | nil => simp at hn
  | cons u us ih =>
    by_cases hfirst : n < u.val.length
    · refine ⟨⟨0, by simp⟩, n, by simp, hfirst, ?_⟩
      simpa only [List.map_cons, List.flatten_cons, List.take_zero, List.map_nil, List.flatten_nil,
        List.nil_append, List.get_eq_getElem, List.getElem_cons_zero] using
        (List.take_append_of_le_length (l₂ := (us.map Subtype.val).flatten) hfirst.le)
    · simp only [List.map_cons, List.flatten_cons, List.length_append] at hn
      obtain ⟨j,t,ht,hlt,he⟩ := ih (n-u.val.length) (by omega)
      refine ⟨j.succ, t, ?_, hlt, ?_⟩
      · simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append]
        omega
      · rw [List.map_cons, List.flatten_cons, List.take_append, he]
        simp only [List.take_of_length_le (le_of_not_gt hfirst), Fin.val_succ, List.take_succ_cons,
          List.map_cons, List.flatten_cons, List.get_eq_getElem, List.getElem_cons_succ, List.append_assoc]

/-- L4-CLOCK: on the same concatenated word, the shared cost at arrival n
is exactly the sum through completed cycles plus the cost of the truncated
next word. The old boxes have not vanished from the original clock. -/
theorem observe_cycles_cut_strict {A : Type*} (size : A → ℝ) (minimum : ℝ) (n : ℕ)
    (hm : ∀ a, minimum ≤ size a) (w : Fin (n+1) → ReturnWord size minimum) :
    ∃ (k : Fin (n+1)) (t : ℕ),
      (n : ℝ) = cyclePrefix returnTime w k.val + t ∧
      observeCycles n w = cyclePrefix returnGain w k.val +
        ((runFrom [] (((w k).val.take t).map size)).length : ℝ) ∧
      t < (w k).val.length := by
  let us := List.ofFn w
  have hn : n < (us.map Subtype.val).flatten.length := by
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (by simpa only [us, List.map_ofFn, concatCycles] using concat_cycles_length_ge w)
  obtain ⟨j,t,hclock,hlt,hcut⟩ := find_arrival_cut us n hn
  have hlen : us.length = n+1 := List.length_ofFn
  let k : Fin (n+1) := Fin.cast hlen j
  have hget : us.get j = w k := by
    simp only [us, List.get_eq_getElem, List.getElem_ofFn]; rfl
  obtain ⟨tail,htail⟩ : ∃ v : List A, ((w k).val.take t) = v := ⟨_,rfl⟩
  let pre := us.take j.val
  let z := (runFrom [] (tail.map size)).length
  have hpre (u : List A) (hu : u ∈ pre.map Subtype.val) : IsFirstReturn size minimum u := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    exact v.property
  have hruns : runFrom [] ((pre.map Subtype.val).flatten.map size) =
      (pre.map fun u => runFrom [] (u.val.map size)).flatten := by
    simpa only [List.map_map, Function.comp_apply] using
      completed_cycles_factorize size minimum (pre.map Subtype.val) hpre hm
  have hclosed : ClosedPrefix (runFrom [] ((pre.map Subtype.val).flatten.map size)) minimum := by
    rw [hruns]
    intro b hb
    obtain ⟨bs,hbs,hb⟩ := List.mem_flatten.mp hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hbs
    exact u.property.2.1 b hb
  have hrun : runFrom [] (((pre.map Subtype.val).flatten ++ tail).map size) =
      ((pre.map fun u => runFrom [] (u.val.map size)).flatten) ++ runFrom [] (tail.map size) := by
    rw [List.map_append, closed_cut_factorizes _ _ hclosed, hruns]
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact hm a
  have hcut' : (concatCycles w).take n = (pre.map Subtype.val).flatten ++ tail := by
    rw [hget, htail] at hcut
    simpa only [us, List.map_ofFn, concatCycles, pre] using hcut
  have hclock' : (n : ℝ) = cyclePrefix returnTime w k.val + t := by
    have haux : (((pre.map Subtype.val).flatten).length : ℝ) = cyclePrefix returnTime w k.val := by
      rw [List.length_flatten, List.map_map]
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [← haux]
    exact_mod_cast hclock
  have hgain : observeCycles n w = cyclePrefix returnGain w k.val + z := by
    unfold observeCycles
    rw [hcut', hrun, List.length_append, Nat.cast_add, List.length_flatten, List.map_map]
    change ((pre.map fun u => (runFrom [] (u.val.map size)).length).sum : ℝ) + z =
      (pre.map returnGain).sum + z
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  refine ⟨k, t, hclock', ?_, ?_⟩
  · rw [htail]; exact hgain
  · simpa only [hget] using hlt

/-- The full cycle law supplies a valid residual certificate for the
already-audited deviation lemma. -/
theorem observe_cycles_has_slice {A : Type*} (size : A → ℝ) (minimum : ℝ) (n : ℕ)
    (hm : ∀ a, minimum ≤ size a) (w : Fin (n+1) → ReturnWord size minimum) :
    HasRenewalSlice returnTime returnGain n w (observeCycles n w) := by
  obtain ⟨k,t,ht,hg,hlt⟩ := observe_cycles_cut_strict size minimum n hm w
  let c := (runFrom [] (((w k).val.take t).map size)).length
  refine ⟨k, t, c, ht, hg, Nat.cast_nonneg _, ?_, ?_⟩
  · have hh := shared_run_length_le [] (((w k).val.take t).map size)
    exact_mod_cast (show c ≤ t by
      simpa [c, List.length_take, min_eq_left hlt.le] using hh)
  · unfold returnTime
    exact_mod_cast hlt.le

end BFAsymptotic
