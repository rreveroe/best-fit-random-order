import BFAsymptotic.CycleCylinder

namespace BFAsymptotic
open CycleLaw

lemma prefix_comparable {A : Type*} {u v w : List A} (hu : u <+: w) (hv : v <+: w) : u <+: v ∨ v <+: u := by
  rcases le_total u.length v.length with h | h
  · left
    rw [List.prefix_iff_eq_take] at hu hv ⊢
    rw [hv, List.take_take, min_eq_left h, ← hu]
  · right
    rw [List.prefix_iff_eq_take] at hu hv ⊢
    rw [hu, List.take_take, min_eq_left h, ← hv]

lemma mass_complement {A : Type*} (p : CycleLaw A) (E : A → Prop) :
    p.mass (fun w => ¬E w) = 1 - p.mass E := by
  classical
  unfold mass average
  have hsum := (p.indicator_summable E).tsum_add (p.indicator_summable (fun w => ¬ E w))
  have hp (w : A) : p.weight w * indicator E w + p.weight w * indicator (fun w => ¬E w) w = p.weight w := by
    by_cases h : E w
    · rw [indicator_yes h, indicator_no (E := fun w => ¬E w) (not_not_intro h), mul_one, mul_zero, add_zero]
    · rw [indicator_no h, indicator_yes (E := fun w => ¬E w) h, mul_zero, mul_one, zero_add]
  simp only [hp, p.total] at hsum
  linarith

/-- Disjoint finite cylinders may be summed under an enclosing event. -/
lemma mass_disjoint_sum_le {X I : Type*} (p : CycleLaw X) (S : Finset I) (E : I → X → Prop) (B : X → Prop)
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ x, E i x → E j x → i = j)
    (hu : ∀ i ∈ S, ∀ x, E i x → B x) :
    (∑ i ∈ S, p.mass (E i)) ≤ p.mass B := by
  classical
  unfold mass average
  have hs (i : I) (_ : i ∈ S) := p.indicator_summable (E i)
  rw [← Summable.tsum_finsetSum hs]
  apply Summable.tsum_le_tsum _ (summable_sum hs) (p.indicator_summable B)
  intro x
  by_cases he : ∃ i ∈ S, E i x
  · obtain ⟨i,hi,he⟩ := he
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [indicator_yes he, indicator_yes (hu i hi x he)]
    · intro j hj hji
      have hn : ¬ E j x := fun hh => hji (hd j hj i hi x hh he)
      rw [indicator_no hn, mul_zero]
  · have hz (i : I) (hi : i ∈ S) : p.weight x * indicator (E i) x = 0 := by
      rw [indicator_no (fun ht => he ⟨i,hi,ht⟩), mul_zero]
    rw [Finset.sum_eq_zero hz]
    exact mul_nonneg (p.nonneg _) (indicator_bdd B _).1

lemma mass_disjoint_sum_eq {X I : Type*} (p : CycleLaw X) (S : Finset I) (E : I → X → Prop) (B : X → Prop)
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ x, E i x → E j x → i = j)
    (hu : ∀ x, B x ↔ ∃ i ∈ S, E i x) :
    (∑ i ∈ S, p.mass (E i)) = p.mass B := by
  classical
  apply le_antisymm (mass_disjoint_sum_le p S E B hd (fun i hi x hx => (hu x).mpr ⟨i,hi,hx⟩))
  unfold mass average
  have hs (i : I) (_ : i ∈ S) := p.indicator_summable (E i)
  rw [← Summable.tsum_finsetSum hs]
  apply Summable.tsum_le_tsum _ (p.indicator_summable B) (summable_sum hs)
  intro x
  by_cases hB : B x
  · obtain ⟨i,hi,hei⟩ := (hu x).mp hB
    rw [indicator_yes hB, ← indicator_yes hei]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (p.nonneg x) (indicator_bdd (E j) x).1) hi
  · rw [indicator_no hB, mul_zero]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (p.nonneg x) (indicator_bdd (E j) x).1)

/-- Initial-arrival marginal of an arbitrary shorter deterministic horizon. -/
theorem iid_mass_take {A : Type*} (p : CycleLaw A) (n : ℕ) (r : ℕ) (hr : r ≤ n)
    (E : List A → Prop) :
    (p.iid n).mass (fun w => E ((List.ofFn w).take r)) = (p.iid r).mass (fun w => E (List.ofFn w)) := by
  induction r generalizing n E with
  | zero =>
    have he : (fun w : Fin 0 → A => E (List.ofFn w)) = fun _ => E [] := by funext w; simp
    simp only [List.take_zero, he]
    unfold mass
    have h₁ : indicator (fun _ : Fin n → A => E []) = fun _ => indicator (fun _ : Unit => E []) () := by
      funext x; rfl
    have h₂ : indicator (fun _ : Fin 0 → A => E []) = fun _ => indicator (fun _ : Unit => E []) () := by
      funext x; rfl
    rw [h₁, h₂, CycleLaw.average_const, CycleLaw.average_const]
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iid_mass_succ, iid_mass_succ]
      congr 1
      funext a
      simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.take_succ_cons] using
        ih n (Nat.le_of_succ_le_succ hr) (fun u => E (a::u))

/-- L4-CODE-LAW: if an injective prefix-free code has normalized cylinder
weights, truncating its word at the deterministic arrival horizon has the
original iid input law. Longer cylinders are handled one finite set at a
time, so no fixed horizon for the completed codewords is assumed. -/
theorem normalized_code_take_mass {A Y : Type*} (p : CycleLaw A) (q : CycleLaw Y) (code : Y → List A)
    (hfree : ∀ i j, code i <+: code j → i = j)
    (hweight : ∀ i, q.weight i = prefixWeight p (code i))
    (n : ℕ) (hlen : ∀ i, n ≤ (code i).length) (E : List A → Prop) :
    q.mass (fun i => E ((code i).take n)) = (p.iid n).mass (fun w => E (List.ofFn w)) := by
  classical
  have one_side (E : List A → Prop) :
      q.mass (fun i => E ((code i).take n)) ≤ (p.iid n).mass (fun w => E (List.ofFn w)) := by
    unfold mass average
    apply (q.indicator_summable _).tsum_le_of_sum_le
    intro S
    let active := S.filter (fun i => E ((code i).take n))
    let H := n + ∑ i ∈ S, (code i).length
    have hH (i : Y) (hi : i ∈ active) : (code i).length ≤ H := by
      have hh := Finset.single_le_sum (f := fun i => (code i).length) (fun j _ => Nat.zero_le _) (Finset.mem_filter.mp hi).1
      exact hh.trans (Nat.le_add_left _ _)
    let C (i : Y) (w : Fin H → A) := code i <+: List.ofFn w
    have hex (i : Y) (hi : i ∈ active) : (p.iid H).mass (C i) = q.weight i :=
      (iid_prefix_cylinder_mass p (code i) H (hH i hi)).trans (hweight i).symm
    have hsum : (∑ i ∈ S, q.weight i * indicator (fun i => E ((code i).take n)) i) =
        ∑ i ∈ active, (p.iid H).mass (C i) := by
      rw [Finset.sum_congr rfl (fun i hi => hex i hi)]
      unfold active
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : E ((code i).take n)
      · rw [indicator_yes (E := fun i => E ((code i).take n)) h, if_pos h, mul_one]
      · rw [indicator_no (E := fun i => E ((code i).take n)) h, if_neg h, mul_zero]
    rw [hsum]
    have hdis (i : Y) (_ : i ∈ active) (j : Y) (_ : j ∈ active) (w : Fin H → A)
        (hi : C i w) (hj : C j w) : i = j := by
      rcases prefix_comparable hi hj with hi' | hj'
      · exact hfree _ _ hi'
      · exact (hfree _ _ hj').symm
    have hc (i : Y) (hi : i ∈ active) (w : Fin H → A) (hp : C i w) : E ((List.ofFn w).take n) := by
      obtain ⟨tail,htail⟩ := hp
      rw [← htail, List.take_append_of_le_length (hlen i)]
      exact (Finset.mem_filter.mp hi).2
    have h := mass_disjoint_sum_le (p.iid H) active C (fun w => E ((List.ofFn w).take n)) hdis hc
    rw [iid_mass_take p H n (Nat.le_add_right _ _) E] at h
    exact h
  apply le_antisymm (one_side E)
  have hrev := one_side (fun w => ¬ E w)
  rw [mass_complement, mass_complement] at hrev
  linarith

end BFAsymptotic
