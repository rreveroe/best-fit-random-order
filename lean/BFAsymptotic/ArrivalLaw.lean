import BFAsymptotic.ArrivalSlice
import BFAsymptotic.PrefixCodeLaw

namespace BFAsymptotic
open CycleLaw BFShared

private theorem cycleBlock_prefix_free {A : Type*} {size : A → ℝ} {minimum : ℝ}
    (u v : List (ReturnWord size minimum)) (hL : u.length = v.length)
    (h : (u.map Subtype.val).flatten <+: (v.map Subtype.val).flatten) : u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hL.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hL
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hL
      simp only [List.map_cons, List.flatten_cons] at h
      have ha : a.val <+: b.val ++ (v.map Subtype.val).flatten :=
        (show a.val <+: a.val ++ (u.map Subtype.val).flatten from ⟨_,rfl⟩).trans h
      have hb : b.val <+: b.val ++ (v.map Subtype.val).flatten := ⟨_,rfl⟩
      have hab : a.val = b.val := by
        rcases prefix_comparable ha hb with h' | h'
        · exact first_return_prefix_unique a.property b.property h'
        · exact (first_return_prefix_unique b.property a.property h').symm
      obtain rfl : a = b := Subtype.ext hab
      have hh : (u.map Subtype.val).flatten <+: (v.map Subtype.val).flatten := by
        obtain ⟨t,ht⟩ := h
        refine ⟨t,?_⟩
        have he : a.val ++ ((u.map Subtype.val).flatten ++ t) = a.val ++ (v.map Subtype.val).flatten := by
          simpa only [List.append_assoc] using ht
        have hdrop := congrArg (fun xs : List A => xs.drop a.val.length) he
        simpa using hdrop
      rw [ih v hL hh]

theorem concat_cycles_prefix_free {A : Type*} {size : A → ℝ} {minimum : ℝ} {m : ℕ}
    (u v : Fin m → ReturnWord size minimum) (h : concatCycles u <+: concatCycles v) : u = v := by
  apply List.ofFn_injective
  apply cycleBlock_prefix_free _ _ (by simp)
  simpa only [List.map_ofFn, concatCycles] using h

/-- A normalized first-return law is specified by an actual summable return
weight with total one, not by stipulating recurrence in the BF model. -/
noncomputable def completeCycleLaw {A : Type*} (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ)
    (hs : Summable (fun u : ReturnWord size minimum => prefixWeight p u.val))
    (h1 : (∑' u : ReturnWord size minimum, prefixWeight p u.val) = 1) : CycleLaw (ReturnWord size minimum) where
  weight u := prefixWeight p u.val
  nonneg u := by
    rw [← iid_prefix_cylinder_mass p u.val u.val.length le_rfl]
    exact (p.iid _).mass_nonneg _
  summable := hs
  total := h1

/-- The complete-word law, when normalized, is unique. Both mean estimates
therefore use exactly the same rate for the same letter law. -/
theorem complete_cycle_law_unique {A : Type*} (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ)
    (q q' : CycleLaw (ReturnWord size minimum))
    (hq : ∀ u, q.weight u = prefixWeight p u.val)
    (hq' : ∀ u, q'.weight u = prefixWeight p u.val) : q = q' := by
  have he : q.weight = q'.weight := funext (fun u => (hq u).trans (hq' u).symm)
  cases q; cases q'; cases he; rfl

/-- L4-EQLAW: every event in the first n arrivals has its original product
mass when reconstructed from enough complete words under the cycle law. -/
theorem iid_cycles_arrival_mass {A : Type*} (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ)
    (q : CycleLaw (ReturnWord size minimum)) (hweight : ∀ u, q.weight u = prefixWeight p u.val)
    (n m : ℕ) (hnm : n ≤ m) (E : List A → Prop) :
    (q.iid m).mass (fun w => E ((concatCycles w).take n)) = (p.iid n).mass (fun w => E (List.ofFn w)) := by
  apply normalized_code_take_mass p (q.iid m) concatCycles concat_cycles_prefix_free _ n
    (fun w => hnm.trans (concat_cycles_length_ge w)) E
  intro w
  have hc := iid_concatenated_cycle_mass p (List.ofFn (fun i => (w i).val))
    (concatCycles w).length (by rfl)
  have he := iid_prefix_cylinder_mass p (concatCycles w) (concatCycles w).length le_rfl
  change (p.iid (concatCycles w).length).mass (fun v => concatCycles w <+: List.ofFn v) = _ at hc
  rw [he] at hc
  rw [q.iid_weight_prod]
  simp only [hweight]
  simpa only [concatCycles, List.map_ofFn, Function.comp_apply, List.prod_ofFn] using hc.symm

/-- The single-clock cost observable of the cycle reconstruction has the
same event probabilities as the original shared BF on its n iid arrivals. -/
theorem iid_cycles_bins_mass {A : Type*} (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ)
    (q : CycleLaw (ReturnWord size minimum)) (hweight : ∀ u, q.weight u = prefixWeight p u.val)
    (n : ℕ) (E : ℝ → Prop) :
    (q.iid (n+1)).mass (fun w => E (observeCycles n w)) =
      (p.iid n).mass (fun w => E ((runFrom [] ((List.ofFn w).map size)).length : ℝ)) :=
  iid_cycles_arrival_mass p size minimum q hweight n (n+1) (Nat.le_succ n)
    (fun u => E ((runFrom [] (u.map size)).length : ℝ))

/-- L4-IID-NORMALIZED: two-term tail on actual original arrivals. Recurrence
(normalization of the complete words) and the exponential moment are inputs,
not consequences of the concentration proof. -/
theorem iid_bins_tail_of_complete_cycles {A : Type*} (p : CycleLaw A) (size : A → ℝ) (minimum : ℝ)
    (hm : ∀ a, minimum ≤ size a) (q : CycleLaw (ReturnWord size minimum))
    (hw : ∀ u, q.weight u = prefixWeight p u.val) (a M : ℝ) (ha : 0 < a)
    (hs : Summable (fun u => q.weight u * Real.exp (a*returnTime u)))
    (hM : q.average (fun u => Real.exp (a*returnTime u)) ≤ M)
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx₀ : 0 ≤ x) (hxₙ : x ≤ n) :
    0 < renewalGaussian a M ∧
    (p.iid n).mass (fun w => x < |((runFrom [] ((List.ofFn w).map size)).length : ℝ) -
      cycleRate q returnTime returnGain * n|) ≤
      2 * Real.exp (-(renewalGaussian a M)*x^2/n) + ((n+1 : ℕ) : ℝ)*M*Real.exp (-(a/2)*x) := by
  have ht := iid_renewal_cycle_tail q returnTime returnGain return_time_one_le
    (fun u => (return_gain_bounds u).1) (fun u => (return_gain_bounds u).2) n hn
    (observeCycles n) (observe_cycles_has_slice size minimum n hm) a M ha hs hM x hx₀ hxₙ
  rw [iid_cycles_bins_mass p size minimum q hw n
    (fun b => x < |b - cycleRate q returnTime returnGain * n|)] at ht
  exact ht

end BFAsymptotic
