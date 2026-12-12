import BFAsymptotic.CycleProduct
import BFAsymptotic.RestartBF

namespace BFAsymptotic
open BFShared CycleLaw

/-- First positive epoch at which the complete load list has no usable bin.
This definition uses the shared run without deleting anything from its state. -/
def IsFirstReturn {A : Type*} (size : A → ℝ) (minimum : ℝ) (u : List A) : Prop :=
  u ≠ [] ∧ ClosedPrefix (runFrom [] (u.map size)) minimum ∧
    ∀ k : ℕ, 0 < k → k < u.length → ¬ClosedPrefix (runFrom [] ((u.take k).map size)) minimum

/-- A completed cycle cannot be a proper prefix of another completed cycle. -/
theorem first_return_prefix_unique {A : Type*} {size : A → ℝ} {minimum : ℝ} {u v : List A}
    (hu : IsFirstReturn size minimum u) (hv : IsFirstReturn size minimum v) (h : u <+: v) : u = v := by
  obtain ⟨w, rfl⟩ := h
  cases w with
  | nil => simp
  | cons a w =>
    have hk : 0 < u.length := List.length_pos_iff.mpr hu.1
    have hlt : u.length < (u ++ a :: w).length := by simp
    have he : (u ++ a :: w).take u.length = u := by
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    exact False.elim (hv.2.2 u.length hk hlt (he.symm ▸ hu.2.1))

/-- A legal complete cycle is a genuine reset for all future arrivals on
the fixed support. This retains past openings in the true cost. -/
theorem first_return_factorizes {A : Type*} {size : A → ℝ} {minimum : ℝ} {u : List A}
    (hu : IsFirstReturn size minimum u) (v : List A) (hm : ∀ a, minimum ≤ size a) :
    runFrom [] ((u ++ v).map size) = runFrom [] (u.map size) ++ runFrom [] (v.map size) := by
  rw [List.map_append]
  apply closed_cut_factorizes _ _ hu.2.1
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact hm a

/-- The ordered prefix weight of a list under independent arrivals. -/
noncomputable def prefixWeight {A : Type*} (p : CycleLaw A) (u : List A) : ℝ := (u.map p.weight).prod

private theorem mass_true {A : Type*} (p : CycleLaw A) {E : A → Prop} (h : ∀ x, E x) : p.mass E = 1 := by
  unfold mass
  have he : indicator E = fun _ => (1 : ℝ) := funext (fun x => indicator_yes (h x))
  rw [he, p.average_const]

/-- L4-CYL: a prefix cylinder has its ordered product weight, regardless
of the horizon beyond that prefix. -/
theorem iid_prefix_cylinder_mass {A : Type*} (p : CycleLaw A) (u : List A) (n : ℕ)
    (hn : u.length ≤ n) : (p.iid n).mass (fun w => u <+: List.ofFn w) = prefixWeight p u := by
  classical
  induction u generalizing n with
  | nil =>
    rw [mass_true _ (fun _ => List.nil_prefix)]
    rfl
  | cons a u ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hlen : u.length ≤ n := Nat.le_of_succ_le_succ hn
      rw [iid_mass_succ]
      let g (x : A) := (p.iid n).mass (fun w => a :: u <+: List.ofFn (Fin.cons x w))
      have hg (x : A) : g x = if x = a then prefixWeight p u else 0 := by
        by_cases hx : x = a
        · subst x
          have he : (fun w : Fin n → A => a::u <+: List.ofFn (Fin.cons a w)) = (fun w => u <+: List.ofFn w) := by
            funext w
            apply propext
            simp [List.ofFn_succ]
          rw [if_pos rfl]
          change (p.iid n).mass (fun w => a::u <+: List.ofFn (Fin.cons a w)) = _
          rw [he, ih n hlen]
        · rw [if_neg hx]
          change (p.iid n).mass (fun w => a::u <+: List.ofFn (Fin.cons x w)) = 0
          apply mass_false
          intro w hp
          exact hx ((List.cons_prefix_cons.mp (by simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using hp)).1).symm
      change p.average g = prefixWeight p (a::u)
      unfold average
      rw [tsum_eq_single a]
      · rw [hg a, if_pos rfl]
        rfl
      · intro x hx
        rw [hg x, if_neg hx, mul_zero]

/-- The event that a specified, ordered block of completed cycles is read
as a prefix has the product of the individual cylinder masses. This
establishes the cylinder calculation; existence and normalization of an
infinite sequence of complete cycles still require the return tail. -/
theorem iid_concatenated_cycle_mass {A : Type*} (p : CycleLaw A) (us : List (List A)) (n : ℕ)
    (hn : us.flatten.length ≤ n) :
    (p.iid n).mass (fun w => us.flatten <+: List.ofFn w) = (us.map (prefixWeight p)).prod := by
  rw [iid_prefix_cylinder_mass p us.flatten n hn]
  induction us with
  | nil => rfl
  | cons u us ih =>
    change prefixWeight p (u ++ us.flatten) = prefixWeight p u * (List.map (prefixWeight p) us).prod
    have ht : us.flatten.length ≤ n := by
      simp only [List.flatten_cons, List.length_append] at hn
      omega
    rw [← ih ht]
    simp [prefixWeight, List.prod_append]

/-- Concatenating completed cycles concatenates their shared load lists. -/
theorem completed_cycles_factorize {A : Type*} (size : A → ℝ) (minimum : ℝ) (us : List (List A))
    (hu : ∀ u ∈ us, IsFirstReturn size minimum u) (hm : ∀ a, minimum ≤ size a) :
    runFrom [] (us.flatten.map size) = (us.map (fun u => runFrom [] (u.map size))).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatten_cons, List.map_cons]
    rw [first_return_factorizes (hu u (by simp)) us.flatten hm, ih]
    exact fun u hu' => hu u (by simp [hu'])

/-- L4-LIKELIHOOD: comparison on an arbitrary finite prefix event. In
particular the event of not having returned by the horizon is admissible;
there is no restriction to already completed cycles. -/
theorem iid_event_likelihood_le {A : Type*} (p q : CycleLaw A) (tilt : ℝ)
    (h : ∀ a, q.weight a ≤ Real.exp tilt * p.weight a) (n : ℕ) (E : (Fin n → A) → Prop) :
    (q.iid n).mass E ≤ Real.exp ((n : ℝ)*tilt) * (p.iid n).mass E := by
  let C := Real.exp ((n : ℝ)*tilt)
  have hw (w : Fin n → A) : (q.iid n).weight w ≤ C * (p.iid n).weight w := by
    rw [q.iid_weight_prod, p.iid_weight_prod]
    calc
      _ ≤ ∏ j : Fin n, Real.exp tilt * p.weight (w j) :=
        Finset.prod_le_prod (fun j _ => q.nonneg (w j)) (fun j _ => h (w j))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.exp_nat_mul]
  unfold mass average
  rw [← tsum_mul_left]
  refine (q.iid n).indicator_summable E |>.tsum_le_tsum ?_ (((p.iid n).indicator_summable E).mul_left C)
  intro w
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw w) (indicator_bdd E w).1

/-- Exact finite first-return words, not including an infinite failure word. -/
abbrev ReturnWord {A : Type*} (size : A → ℝ) (minimum : ℝ) := {u : List A // IsFirstReturn size minimum u}

/-- L4-MOMENT-TRANSFER: the length moment remains uniformly bounded on the
actual complete-return words of a nearby letter law. This does not assume
or conclude that the return-word weights sum to one. -/
theorem return_word_moment_le {A : Type*} (p q : CycleLaw A) (size : A → ℝ) (minimum a : ℝ)
    (hratio : ∀ v, q.weight v ≤ Real.exp (a/2) * p.weight v)
    (hExp : Summable (fun u : ReturnWord size minimum => prefixWeight p u.val * Real.exp (a*u.val.length))) :
    Summable (fun u : ReturnWord size minimum => prefixWeight q u.val * Real.exp ((a/2)*u.val.length)) ∧
      (∑' u : ReturnWord size minimum, prefixWeight q u.val * Real.exp ((a/2)*u.val.length)) ≤
      ∑' u : ReturnWord size minimum, prefixWeight p u.val * Real.exp (a*u.val.length) := by
  let f (u : ReturnWord size minimum) := prefixWeight q u.val * Real.exp ((a/2)*u.val.length)
  let g (u : ReturnWord size minimum) := prefixWeight p u.val * Real.exp (a*u.val.length)
  have hn (u : ReturnWord size minimum) : 0 ≤ f u := by
    unfold f
    rw [← iid_prefix_cylinder_mass q u.val u.val.length le_rfl]
    exact mul_nonneg ((q.iid _).mass_nonneg _) (Real.exp_nonneg _)
  have hc (u : ReturnWord size minimum) : f u ≤ g u := by
    have h := iid_event_likelihood_le p q (a/2) hratio u.val.length (fun w => u.val <+: List.ofFn w)
    rw [iid_prefix_cylinder_mass q _ _ le_rfl, iid_prefix_cylinder_mass p _ _ le_rfl] at h
    calc
      _ ≤ (Real.exp ((u.val.length : ℝ)*(a/2)) * prefixWeight p u.val) * Real.exp ((a/2)*u.val.length) :=
        mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
      _ = _ := by
        unfold g
        rw [mul_right_comm, ← Real.exp_add]
        have he : (u.val.length : ℝ)*(a/2) + (a/2)*u.val.length = a*u.val.length := by ring
        rw [he, mul_comm]
  have hsum := Summable.of_nonneg_of_le hn hc hExp
  exact ⟨hsum, hsum.tsum_le_tsum hc hExp⟩

end BFAsymptotic
