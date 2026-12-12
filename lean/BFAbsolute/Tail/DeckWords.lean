import BFAbsolute.Tail.ConditionalDeck
import BFAbsolute.Cert.WordTransform

namespace BFAbsolute.Tail

open scoped BigOperators

noncomputable section

variable {A C Ω D : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype Ω] [Nonempty Ω] [Fintype D] [DecidableEq D]

/-- Probability of a value under a finite uniform source. -/
def pushMass (f : Ω → D) (d : D) : ℝ := eventMean (fun w => f w = d) (fun _ => 1)

omit [Nonempty Ω] in
theorem pushMass_expect (f : Ω → D) (g : D → ℝ) : (∑ d, pushMass f d * g d) = 𝔼 ω : Ω, g (f ω) := by
  have hg (d : D) : pushMass f d * g d = eventMean (fun ω => f ω = d) (fun _ => g d) := by
    unfold pushMass eventMean
    rw [Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro ω _
    by_cases h : f ω = d <;> simp [onEvent, h]
  simp only [hg, eventMean]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (f ω)]
  · simp [onEvent]
  · intro d _ hd
    simp [onEvent, Ne.symm hd]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem pushMass_isLaw (f : Ω → D) : IsLaw (pushMass f) := by
  refine ⟨fun d => Finset.expect_nonneg fun w _ => ?_, ?_⟩
  · unfold onEvent
    split <;> norm_num
  · simpa only [mul_one] using (pushMass_expect f (fun _ => 1)).trans (Fintype.expect_const _)

omit [Nonempty Ω] [Fintype D] in
theorem pushMass_pos_witness (f : Ω → D) (d : D) (h : 0 < pushMass f d) : ∃ ω, f ω = d := by
  by_contra! hn
  have hz : pushMass f d = 0 := by
    apply Finset.expect_eq_zero
    intro ω _
    simp [onEvent, hn ω]
  linarith only [h, hz]

/-- Read an arbitrary fixed tuple of distinct slots of a uniform permutation. -/
def deckWord {m : ℕ} (J : Fin m ↪ A) (role : A → C) (π : Equiv.Perm A) : Fin m → C :=
  fun j => role (π (J j))

def deckMass {m : ℕ} (J : Fin m ↪ A) (role : A → C) (w : Fin m → C) : ℝ := pushMass (deckWord J role) w

def deckSites {m : ℕ} (J : Fin m ↪ A) : Finset A := Finset.univ.map J

omit [Fintype A] [Nonempty A] [DecidableEq A] in
@[simp] theorem deckSites_card {m : ℕ} (J : Fin m ↪ A) : (deckSites J).card = m := by simp [deckSites]

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem mem_deckSites {m : ℕ} (J : Fin m ↪ A) (j : Fin m) : J j ∈ deckSites J :=
  Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

def beforeLast {m : ℕ} (J : Fin (m + 1) ↪ A) : Fin m ↪ A := Fin.castSuccEmb.trans J

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem last_not_before {m : ℕ} (J : Fin (m + 1) ↪ A) : J (Fin.last m) ∉ deckSites (beforeLast J) := by
  rintro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  have he : j.castSucc = Fin.last m := J.injective hj
  have hv := congrArg Fin.val he
  simp only [Fin.val_last, Fin.coe_castSucc] at hv
  have hlt := j.isLt
  omega

/-- Remaining role fractions expressed directly as functions of the revealed
role word. Values on impossible histories require no law assumption. -/
def afterWordLaw {m : ℕ} (role : A → C) (w : Fin m → C) (c : C) : ℝ :=
  ((Fintype.card A : ℝ) * populationLaw role c - ∑ i, categoryHit id c (w i)) / ((Fintype.card A : ℝ) - m)

omit [Nonempty A] [DecidableEq A] [Fintype C] in
theorem afterWordLaw_eq_remaining {m : ℕ} (J : Fin m ↪ A) (role : A → C) (π : Equiv.Perm A) :
    afterWordLaw role (deckWord J role π) = remainingLaw (deckSites J) role π := by
  funext c
  simp only [afterWordLaw, remainingLaw, readSum, deckSites, Finset.sum_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  rfl

omit [Nonempty A] in
theorem deckMass_isLaw {m : ℕ} (J : Fin m ↪ A) (role : A → C) : IsLaw (deckMass J role) := pushMass_isLaw _

theorem afterWordLaw_isLaw {m : ℕ} (J : Fin m ↪ A) (role : A → C) (hm : m < Fintype.card A)
    (w : Fin m → C) (hw : 0 < deckMass J role w) : IsLaw (afterWordLaw role w) := by
  obtain ⟨π, rfl⟩ := pushMass_pos_witness (deckWord J role) w hw
  rw [afterWordLaw_eq_remaining J role π]
  exact remainingLaw_isLaw _ _ _ (by simpa only [deckSites_card] using hm)

theorem afterWordLaw_supported {m : ℕ} (J : Fin m ↪ A) (role : A → C) (hm : m < Fintype.card A)
    (w : Fin m → C) (hw : 0 < deckMass J role w) : SupportedBy (afterWordLaw role w) (populationLaw role) := by
  obtain ⟨π, rfl⟩ := pushMass_pos_witness (deckWord J role) w hw
  rw [afterWordLaw_eq_remaining J role π]
  exact remainingLaw_supported _ _ _ (by simpa only [deckSites_card] using hm)

omit [Nonempty A] [Fintype C] in
/-- Adjacent-stage factorization of the exact without-replacement word law. -/
theorem deckMass_snoc {m : ℕ} (J : Fin (m + 1) ↪ A) (role : A → C) (w : Fin m → C) (c : C) :
    deckMass J role (Fin.snoc w c) = deckMass (beforeLast J) role w * afterWordLaw role w c := by
  let K := beforeLast J
  let a := J (Fin.last m)
  let S := deckSites K
  let H := fun (π : Equiv.Perm A) => deckWord K role π = w
  have ha : a ∉ S := last_not_before J
  have hfix (b : A) (hb : b ∉ S) (π : Equiv.Perm A) : H ((Equiv.swap a b).trans π) ↔ H π := by
    have he : deckWord K role ((Equiv.swap a b).trans π) = deckWord K role π := by
      funext j
      have hj := mem_deckSites K j
      have h₀ : K j ≠ a := fun h => ha (h ▸ hj)
      have h₁ : K j ≠ b := fun h => hb (h ▸ hj)
      change role (π (Equiv.swap a b (K j))) = role (π (K j))
      rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
    change (deckWord K role ((Equiv.swap a b).trans π) = w) ↔ (deckWord K role π = w)
    rw [he]
  have he (π : Equiv.Perm A) : deckWord J role π = Fin.snoc w c ↔ H π ∧ role (π a) = c := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have hh := congrArg Fin.init h
        simpa only [Fin.init_snoc] using hh
      · have hh := congrFun h (Fin.last m)
        simpa only [Fin.snoc_last] using hh
    · rintro ⟨h, h'⟩
      have hinit : Fin.init (deckWord J role π) = w := h
      have hlast : deckWord J role π (Fin.last m) = c := h'
      rw [← Fin.snoc_init_self (deckWord J role π), hinit, hlast]
  calc
    _ = eventMean H (fun π => categoryHit role c (π a)) := by
      unfold deckMass pushMass eventMean
      apply Finset.expect_congr rfl
      intro π _
      by_cases h : H π
      · by_cases h' : role (π a) = c
        · have hh := (he π).mpr ⟨h, h'⟩
          simp only [onEvent, if_pos h, if_pos hh, categoryHit, if_pos h']
        · have hh := fun hy => h' ((he π).mp hy).2
          simp only [onEvent, if_pos h, if_neg hh, categoryHit, if_neg h']
      · have hh := fun hy => h ((he π).mp hy).1
        simp only [onEvent, if_neg h, if_neg hh]
    _ = eventMean H (fun π => remainingLaw S role π c) :=
      remainingLaw_given_event S role c a (last_not_before J) H hfix
    _ = deckMass K role w * afterWordLaw role w c := by
      unfold deckMass pushMass eventMean
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro π _
      change onEvent H (fun π => remainingLaw S role π c) π = onEvent H (fun _ => 1) π * afterWordLaw role w c
      by_cases h : H π
      · have hw : deckWord K role π = w := h
        have hp := congrFun (afterWordLaw_eq_remaining K role π) c
        rw [hw] at hp
        simp only [onEvent, if_pos h, one_mul, hp, S]
      · simp [onEvent, h]

end

end BFAbsolute.Tail
