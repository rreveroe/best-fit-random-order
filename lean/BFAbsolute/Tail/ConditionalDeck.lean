import BFAbsolute.Tail.Depletion

namespace BFAbsolute.Tail

open scoped BigOperators

noncomputable section

variable {Ω A C : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype C] [DecidableEq C]

def onEvent (H : Ω → Prop) (g : Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact if H ω then g ω else 0

/-- Unnormalized expectation restricted to an event. -/
def eventMean (H : Ω → Prop) (g : Ω → ℝ) : ℝ := 𝔼 ω : Ω, onEvent H g ω

omit [Nonempty A] [Fintype C] in
/-- Computing a conditional next-slot distribution does not require that the
history specify the label identities. It only needs to be unchanged by swaps
of unread slots. -/
theorem remainingLaw_given_event (S : Finset A) (role : A → C) (c : C) (a : A) (ha : a ∉ S)
    (H : Equiv.Perm A → Prop)
    (hfix : ∀ b ∉ S, ∀ π : Equiv.Perm A, H ((Equiv.swap a b).trans π) ↔ H π) :
    eventMean H (fun π => categoryHit role c (π a)) = eventMean H (fun π => remainingLaw S role π c) := by
  classical
  let U := (Finset.univ : Finset A) \ S
  let E (b : A) := eventMean H (fun π => categoryHit role c (π b))
  have hU : (U.card : ℝ) = (Fintype.card A : ℝ) - (S.card : ℝ) := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Nat.cast_sub (Finset.card_le_univ S)]
  have hpos : 0 < (U.card : ℝ) := by
    have hu : a ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
    exact_mod_cast Finset.card_pos.mpr ⟨a, hu⟩
  have hswap (b : A) (hb : b ∈ U) : E b = E a := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap a b))
    intro π
    change onEvent H (fun τ => categoryHit role c (τ b)) π =
      onEvent H (fun τ => categoryHit role c (τ a)) ((Equiv.swap a b).trans π)
    unfold onEvent
    rw [if_congr (hfix b (Finset.mem_sdiff.mp hb).2 π) rfl rfl]
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  have hsum : (∑ b ∈ U, E b) = (U.card : ℝ) * E a := by
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
  have he : E a = (∑ b ∈ U, E b) / (U.card : ℝ) := by
    apply (eq_div_iff hpos.ne').mpr
    rw [hsum, mul_comm]
  change E a = _
  rw [he]
  dsimp only [E, eventMean]
  rw [← Finset.expect_sum_comm, Finset.expect_div]
  apply Finset.expect_congr rfl
  intro π _
  by_cases hh : H π
  · simp only [onEvent, if_pos hh]
    have ht : (∑ b ∈ U, categoryHit role c (π b)) =
        (Fintype.card A : ℝ) * populationLaw role c - readSum S (categoryHit role c) π := by
      apply eq_sub_iff_add_eq.mpr
      unfold readSum
      dsimp only [U]
      rw [Finset.sum_sdiff (Finset.subset_univ S), Equiv.sum_comp π (categoryHit role c)]
      exact (Fintype.card_mul_expect (categoryHit role c)).symm
    rw [ht, hU]
    rfl
  · simp [onEvent, hh]

end

end BFAbsolute.Tail
