import BFAbsolute.Head.DosaSgallWeight
import BFAbsolute.Cut.Receipts

/-! Lower charges on actual BF bins for Dósa–Sgall Lemmas 4.4(ii) and 4.8. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- Final load of a bin that actually exists. -/
noncomputable def bfLoad (I : Instance) (π : Order I) (b : Fin (bins I π)) : ℝ :=
  load (stateAfter I π I.n) b.val

/-- Final modified weight, summing precisely the labels placed in this bin. -/
noncomputable def bfWeight (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (b : Fin (bins I π)) : ℝ :=
  ∑ j ∈ receipts I π b.val I.n, itemWeight I.size d₀ f₁ (π j)

/-- The actual final receipt set is a singleton with size at most one half. -/
def SmallSingleton (I : Instance) (π : Order I) (b : Fin (bins I π)) (j : Fin I.n) : Prop :=
  receipts I π b.val I.n = {j} ∧ I.size (π j) ≤ 1 / 2

/-- Each qualifying BF bin receives at least one of the paper's H-items. -/
def ReceivesH (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (b : Fin (bins I π)) : Prop :=
  ∃ j ∈ receipts I π b.val I.n, IsHItem I.size d₀ f₁ (π j)

private theorem bfLoad_eq_get (I : Instance) (π : Order I) (b : Fin (bins I π)) :
    bfLoad I π b = (stateAfter I π I.n).get b := by
  have h : b.val < (stateAfter I π I.n).length := b.isLt
  simp [bfLoad, load, List.get_eq_getElem, List.getElem?_eq_getElem h]

theorem bfLoad_singleton (I : Instance) (π : Order I) (b : Fin (bins I π)) (j : Fin I.n)
    (h : receipts I π b.val I.n = {j}) : bfLoad I π b = I.size (π j) := by
  rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl, h, Finset.sum_singleton]

/-- In particular there is at most one choice of the small dedicated bin. -/
theorem smallSingleton_unique (I : Instance) (π : Order I) {b c : Fin (bins I π)}
    {j k : Fin I.n} (hb : SmallSingleton I π b j) (hc : SmallSingleton I π c k) : b = c := by
  by_contra hne
  have hp := pair_load_gt_one I π I.n le_rfl b c hne
  rw [← bfLoad_eq_get, ← bfLoad_eq_get, bfLoad_singleton I π b j hb.1,
    bfLoad_singleton I π c k hc.1] at hp
  linarith [hb.2, hc.2]

/-- Every other bin is strictly heavier than one minus the singleton size. -/
theorem other_bfLoad_of_singleton (I : Instance) (π : Order I) (b₀ b : Fin (bins I π))
    (j : Fin I.n) (hs : receipts I π b₀.val I.n = {j}) (hne : b ≠ b₀) :
    1 - I.size (π j) < bfLoad I π b := by
  have hp := pair_load_gt_one I π I.n le_rfl b b₀ hne
  rw [← bfLoad_eq_get, ← bfLoad_eq_get, bfLoad_singleton I π b₀ j hs] at hp
  linarith

private theorem two_labels_size_le_of_same_row (I : Instance) {m : ℕ}
    (p : Label I → Fin m) (hp : ∀ r, rowLoad I p r ≤ 1) {u v : Label I}
    (hne : u ≠ v) (he : p u = p v) : I.size u + I.size v ≤ 1 := by
  classical
  have hsub : {u, v} ⊆ (Finset.univ.filter fun a : Label I => p a = p u) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [he]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun a _ _ => (I.size_pos a).le)
  rw [Finset.sum_pair hne] at hsum
  exact hsum.trans (hp (p u))

/-- The paper's special huge label cannot be in a dedicated (singleton) BF bin:
its offline row contains `d₀`, whereas two distinct BF singleton bins have
strictly more than unit combined size. -/
theorem f1_not_singleton (I : Instance) (π : Order I) {m : ℕ}
    (p : Label I → Fin m) (hp : ∀ r, rowLoad I p r ≤ 1)
    (b₀ b : Fin (bins I π)) (j₀ j : Fin I.n) (h₀ : SmallSingleton I π b₀ j₀)
    (hhuge : 1 / 2 < I.size (π j)) (hco : p (π j₀) = p (π j)) :
    receipts I π b.val I.n ≠ {j} := by
  intro h
  have hn : π j₀ ≠ π j := by
    intro he
    linarith [h₀.2, congrArg I.size he]
  have hne : b₀ ≠ b := by
    intro he
    subst b
    have he' : ({j₀} : Finset (Fin I.n)) = {j} := h₀.1.symm.trans h
    exact hn (congrArg π (Finset.singleton_inj.mp he'))
  have hpair := pair_load_gt_one I π I.n le_rfl b₀ b hne
  rw [← bfLoad_eq_get, ← bfLoad_eq_get, bfLoad_singleton I π b₀ j₀ h₀.1,
    bfLoad_singleton I π b j h] at hpair
  exact (not_lt_of_ge (two_labels_size_le_of_same_row I p hp hn hco)) hpair

/-- Every dedicated bin has an H-item once the distinguished labels satisfy
the paper's singleton selection and offline-row condition. -/
theorem dedicated_receivesH (I : Instance) (π : Order I) {m : ℕ}
    (p : Label I → Fin m) (hp : ∀ r, rowLoad I p r ≤ 1) (d₀ f₁ : Option (Label I))
    (hselect : ∀ b j, SmallSingleton I π b j → d₀ = some (π j))
    (hspecial : ∀ a, f₁ = some a → ∃ b j, SmallSingleton I π b j ∧ p (π j) = p a)
    (b : Fin (bins I π)) (j : Fin I.n) (hs : receipts I π b.val I.n = {j}) :
    ReceivesH I π d₀ f₁ b := by
  refine ⟨j, by simp [hs], ?_⟩
  by_cases hsize : I.size (π j) ≤ 1 / 2
  · exact Or.inl (hselect b j ⟨hs, hsize⟩)
  · have hhuge := lt_of_not_ge hsize
    refine Or.inr ⟨hhuge, fun hf => ?_⟩
    obtain ⟨b₀, j₀, h₀, hco⟩ := hspecial (π j) hf
    exact f1_not_singleton I π p hp b₀ b j₀ j h₀ hhuge hco hs

/-- For the huge-first class, its huge opener other than `f₁` is the H-witness.
Only its actual membership is needed here. -/
theorem receivesH_of_ordinary_huge (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (b : Fin (bins I π)) (j : Fin I.n) (hj : j ∈ receipts I π b.val I.n)
    (hhuge : 1 / 2 < I.size (π j)) (hf : f₁ ≠ some (π j)) : ReceivesH I π d₀ f₁ b :=
  ⟨j, hj, Or.inr ⟨hhuge, hf⟩⟩

private theorem bfWeight_eq (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (b : Fin (bins I π)) : bfWeight I π d₀ f₁ b =
    (6 / 5) * bfLoad I π b + ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size d₀ f₁ (π j) := by
  rw [bfWeight, bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl]
  simp only [itemWeight, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_bonus_nonneg (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (S : Finset (Fin I.n)) : 0 ≤ ∑ j ∈ S, modifiedBonus I.size d₀ f₁ (π j) :=
  Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)

/-- Lemma 4.8(i) on any family of actual BF bins of size at least five sixths. -/
theorem big_bfWeight (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (S : Finset (Fin (bins I π))) (hbig : ∀ b ∈ S, 5 / 6 ≤ bfLoad I π b) :
    (S.card : ℝ) ≤ ∑ b ∈ S, bfWeight I π d₀ f₁ b := by
  calc
    (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b hb
      rw [bfWeight_eq]
      linarith [hbig b hb, sum_bonus_nonneg I π d₀ f₁ (receipts I π b.val I.n)]

private theorem ordinary_H_bonus (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (b : Fin (bins I π)) (hH : ReceivesH I π d₀ f₁ b)
    (hd : ∀ j ∈ receipts I π b.val I.n, d₀ ≠ some (π j)) :
    2 / 5 ≤ ∑ j ∈ receipts I π b.val I.n, modifiedBonus I.size d₀ f₁ (π j) := by
  obtain ⟨j, hj, hd' | ⟨hhuge, hnotf⟩⟩ := hH
  · exact (hd j hj hd').elim
  · have h := Finset.single_le_sum (f := fun k => modifiedBonus I.size d₀ f₁ (π k))
      (fun k _ => (bonusFloor_nonneg _).trans
        (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π k)).le)) hj
    change modifiedBonus I.size d₀ f₁ (π j) ≤ _ at h
    rwa [modifiedBonus, if_neg (hd j hj), if_neg hnotf, if_pos hhuge] at h

private theorem bfWeight_no_d0_point (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (b : Fin (bins I π)) (hh : ReceivesH I π none f₁ b) : 1 < bfWeight I π none f₁ b := by
  have hbon := ordinary_H_bonus I π none f₁ b hh (by simp)
  obtain ⟨j, hj, hd | ⟨hhuge, _⟩⟩ := hh
  · cases hd
  · have hload : I.size (π j) ≤ bfLoad I π b := by
      rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl]
      exact Finset.single_le_sum (fun k _ => (I.size_pos (π k)).le) hj
    rw [bfWeight_eq]
    linarith

/-- The case without a small singleton: each such BF bin is paid by a huge
H-item and its own actual load. -/
theorem bfWeight_of_no_d0 (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (S : Finset (Fin (bins I π))) (hH : ∀ b ∈ S, ReceivesH I π none f₁ b) :
    (S.card : ℝ) ≤ ∑ b ∈ S, bfWeight I π none f₁ b := by
  calc
    (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun b hb => (bfWeight_no_d0_point I π f₁ b (hH b hb)).le)

/-- A nonempty family of H-bins pays strictly more than its cardinality when
there is no small singleton. This strictness matters for residue four. -/
theorem bfWeight_of_no_d0_strict (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (S : Finset (Fin (bins I π))) (hne : S.Nonempty) (hH : ∀ b ∈ S, ReceivesH I π none f₁ b) :
    (S.card : ℝ) < ∑ b ∈ S, bfWeight I π none f₁ b := by
  obtain ⟨b, hb⟩ := hne
  calc
    (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
    _ < _ := Finset.sum_lt_sum (fun c hc => (bfWeight_no_d0_point I π f₁ c (hH c hc)).le)
      ⟨b, hb, bfWeight_no_d0_point I π f₁ b (hH b hb)⟩

private theorem bfWeight_d0 (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (b₀ : Fin (bins I π)) (j : Fin I.n) (hs : SmallSingleton I π b₀ j) :
    bfWeight I π (some (π j)) f₁ b₀ = 1 - (9 / 5) * (1 / 2 - I.size (π j)) := by
  rw [bfWeight_eq, bfLoad_singleton I π b₀ j hs.1, hs.1, Finset.sum_singleton,
    modifiedBonus, if_pos rfl]
  ring

private theorem other_H_bonus (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (b₀ b : Fin (bins I π)) (j : Fin I.n) (hs : SmallSingleton I π b₀ j) (hne : b ≠ b₀)
    (hH : ReceivesH I π (some (π j)) f₁ b) :
    2 / 5 ≤ ∑ k ∈ receipts I π b.val I.n, modifiedBonus I.size (some (π j)) f₁ (π k) := by
  apply ordinary_H_bonus I π _ _ _ hH
  intro k hk h
  have hj : j ∈ receipts I π b₀.val I.n := by rw [hs.1]; simp
  have he : j = k := π.injective (Option.some.inj h)
  subst k
  exact hne (Fin.ext ((mem_receipts.mp hk).2.trans ((mem_receipts.mp hj).2.symm)))

/-- Lemma 4.8(ii)'s bound on a set of actual bins containing the distinguished
small singleton. The class-to-H-item premise remains explicit. -/
theorem bfWeight_of_d0 (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (S : Finset (Fin (bins I π))) (b₀ : Fin (bins I π)) (j : Fin I.n)
    (hs : SmallSingleton I π b₀ j) (hb₀ : b₀ ∈ S) (hc : 3 ≤ S.card)
    (hH : ∀ b ∈ S, ReceivesH I π (some (π j)) f₁ b) :
    (S.card : ℝ) < ∑ b ∈ S, bfWeight I π (some (π j)) f₁ b := by
  let Δ := (1 / 2 : ℝ) - I.size (π j)
  have hn : 0 ≤ Δ := sub_nonneg.mpr hs.2
  have htwo' : 2 ≤ (S.erase b₀).card := by
    have := Finset.card_erase_add_one hb₀
    omega
  have hpoint (b) (hb : b ∈ S.erase b₀) :
      1 + (6 / 5) * Δ < bfWeight I π (some (π j)) f₁ b := by
    have he := Finset.mem_erase.mp hb
    have hl := other_bfLoad_of_singleton I π b₀ b j hs.1 he.1
    have hb := other_H_bonus I π f₁ b₀ b j hs he.1 (hH b he.2)
    rw [bfWeight_eq]
    dsimp [Δ]
    linarith
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase b₀).card)
  have hother := Finset.sum_lt_sum (fun b hb => (hpoint b hb).le) ⟨b, hb, hpoint b hb⟩
  have hcard : (S.card : ℝ) = ((S.erase b₀).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_erase_add_one hb₀).symm
  have htwo : (2 : ℝ) ≤ (S.erase b₀).card := by
    exact_mod_cast htwo'
  have hm := mul_le_mul_of_nonneg_right htwo hn
  have ht := Finset.sum_erase_add S (bfWeight I π (some (π j)) f₁) hb₀
  rw [bfWeight_d0 I π f₁ b₀ j hs] at ht
  change (∑ b ∈ S.erase b₀, bfWeight I π (some (π j)) f₁ b) + (1 - (9 / 5) * Δ) = _ at ht
  simp only [Finset.sum_const, nsmul_eq_mul] at hother
  nlinarith only [hcard, hm, ht, hother, hn]

/-- The strengthened part of Lemma 4.8: one bin of load at least `7/12`
pays its own extra tenth. The rest contains the small singleton and at
least two other H-bins, so still strictly pays for itself. -/
theorem bfWeight_extra_tenth_of_d0 (I : Instance) (π : Order I) (f₁ : Option (Label I))
    (S : Finset (Fin (bins I π))) (b₀ b : Fin (bins I π)) (j : Fin I.n)
    (hs : SmallSingleton I π b₀ j) (hb₀ : b₀ ∈ S) (hb : b ∈ S) (hc : 4 ≤ S.card)
    (hH : ∀ c ∈ S, ReceivesH I π (some (π j)) f₁ c) (hl : 7 / 12 ≤ bfLoad I π b) :
    (S.card : ℝ) + 1 / 10 < ∑ c ∈ S, bfWeight I π (some (π j)) f₁ c := by
  have hn : b ≠ b₀ := by
    rintro rfl
    rw [bfLoad_singleton I π b j hs.1] at hl
    linarith [hs.2]
  have hcard := Finset.card_erase_add_one hb
  have hrest := bfWeight_of_d0 I π f₁ (S.erase b) b₀ j hs
    (Finset.mem_erase.mpr ⟨hn.symm, hb₀⟩) (by omega)
    (fun c hc => hH c (Finset.mem_of_mem_erase hc))
  have hbon := other_H_bonus I π f₁ b₀ b j hs hn (hH b hb)
  have hpay : 11 / 10 ≤ bfWeight I π (some (π j)) f₁ b := by
    rw [bfWeight_eq]
    linarith
  have ht := Finset.sum_erase_add S (bfWeight I π (some (π j)) f₁) hb
  have hcard' : ((S.erase b).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  linarith only [hrest, hpay, ht, hcard']

/-- Lemma 4.4(ii), for any chosen set of actual BF bins containing the small
singleton; specialization to the dedicated and huge-first family is immediate. -/
theorem bfLoad_sum_of_d0 (I : Instance) (π : Order I)
    (S : Finset (Fin (bins I π))) (b₀ : Fin (bins I π)) (j : Fin I.n)
    (hs : SmallSingleton I π b₀ j) (hb₀ : b₀ ∈ S) :
    (S.card : ℝ) / 2 + ((S.card : ℝ) - 2) * (1 / 2 - I.size (π j)) ≤
      ∑ b ∈ S, bfLoad I π b := by
  have hother : (∑ _b ∈ S.erase b₀, (1 - I.size (π j))) ≤
      ∑ b ∈ S.erase b₀, bfLoad I π b := by
    apply Finset.sum_le_sum
    intro b hb
    exact (other_bfLoad_of_singleton I π b₀ b j hs.1 (Finset.mem_erase.mp hb).1).le
  have hcard : (S.card : ℝ) = ((S.erase b₀).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_erase_add_one hb₀).symm
  have ht := Finset.sum_erase_add S (bfLoad I π) hb₀
  rw [bfLoad_singleton I π b₀ j hs.1] at ht
  simp only [Finset.sum_const, nsmul_eq_mul] at hother
  rw [hcard]
  nlinarith only [hother, ht]

/-- The final typed destination reuses the opening-order index in `destAt`. -/
noncomputable def finalDest (I : Instance) (π : Order I) (j : Fin I.n) : Fin (bins I π) :=
  ⟨destAt I π j, (destAt_lt I π j).trans_le
    (length_mono_between I π (by omega : j.val + 1 ≤ I.n) le_rfl)⟩

/-- BF weights and optimal-row weights account for the same total label mass. -/
theorem sum_bfWeight (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I)) :
    (∑ b : Fin (bins I π), bfWeight I π d₀ f₁ b) =
      ∑ a : Label I, itemWeight I.size d₀ f₁ a := by
  classical
  have hf (b : Fin (bins I π)) :
      receipts I π b.val I.n = Finset.univ.filter (fun j => finalDest I π j = b) := by
    ext j
    simp [Fin.ext_iff, eq_comm, finalDest, j.isLt]
  simp only [bfWeight, hf]
  rw [Finset.sum_fiberwise Finset.univ (finalDest I π) (fun j => itemWeight I.size d₀ f₁ (π j))]
  exact Equiv.sum_comp π (itemWeight I.size d₀ f₁)

end BFAbsolute.DosaSgall
