import BFAbsolute.Prefix.HuntDyson
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

namespace BFAbsolute.Prefix

open scoped BigOperators

/-- Average of a single entry of a uniformly reindexed finite type. -/
theorem expect_perm_apply {A : Type*} [Fintype A] [DecidableEq A] (a : A) (f : A → ℝ) :
    (𝔼 π : Equiv.Perm A, f (π a)) = 𝔼 b : A, f b := by
  letI : Nonempty A := ⟨a⟩
  have he (b : A) : (𝔼 π : Equiv.Perm A, f (π b)) = 𝔼 π : Equiv.Perm A, f (π a) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap a b))
    intro π
    change f (π b) = f (π (Equiv.swap a b a))
    rw [Equiv.swap_apply_left]
  have hf (π : Equiv.Perm A) : (𝔼 b : A, f (π b)) = 𝔼 b : A, f b :=
    Fintype.expect_equiv π _ _ (fun _ => rfl)
  have hmean (c : ℝ) : (𝔼 _π : Equiv.Perm A, c) = c := Fintype.expect_const _
  have hmean' (c : ℝ) : (𝔼 _b : A, c) = c := Fintype.expect_const _
  calc
    _ = (𝔼 _b : A, (𝔼 π : Equiv.Perm A, f (π a))) := (hmean' _).symm
    _ = (𝔼 b : A, 𝔼 π : Equiv.Perm A, f (π b)) := Finset.expect_congr rfl fun j _ => (he j).symm
    _ = (𝔼 π : Equiv.Perm A, 𝔼 b : A, f (π b)) := Finset.expect_comm _ _ _
    _ = _ := (Finset.expect_congr rfl (fun π _ => hf π)).trans (hmean _)

/-- Any word of length `m` uses at most `m` distinct labels; they can all be moved
into the initial `m` labels by one permutation of the whole population. -/
theorem compress_word {m n : ℕ} (h : m ≤ n) (w : Fin m → Fin n) :
    ∃ e : Equiv.Perm (Fin n), ∃ f : Fin m → Fin m, ∀ j, e (w j) = (f j).castLE h := by
  classical
  let S := Finset.univ.image w
  have hcard : S.card ≤ m := Finset.card_image_le.trans (by simp)
  have hj (j : Fin m) : w j ∈ S := Finset.mem_image_of_mem w (Finset.mem_univ j)
  let g : ↥S → Fin m := fun b => (Fintype.equivFin ↥S b).castLE (by simpa using hcard)
  have hg : Function.Injective g := by
    intro u v he
    apply (Fintype.equivFin ↥S).injective
    apply Fin.ext
    exact congrArg (fun k : Fin m => k.val) he
  let a (b : Fin n) : Fin n := if hb : b ∈ S then (g ⟨b, hb⟩).castLE h else b
  have hinj : Set.InjOn a (S : Set (Fin n)) := by
    intro i hi j hj' he
    change i ∈ S at hi
    change j ∈ S at hj'
    simp only [a, dif_pos hi, dif_pos hj'] at he
    have he' : g ⟨i, hi⟩ = g ⟨j, hj'⟩ := Fin.ext (congrArg (fun k : Fin n => k.val) he)
    exact congrArg Subtype.val (hg he')
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n)
    (t := (Finset.univ : Finset (Fin n))) (by simp) (s := S) (f := a) (Finset.subset_univ _) hinj
  let e' := e.trans (Equiv.subtypeUnivEquiv (fun b => Finset.mem_univ b))
  refine ⟨e', fun j => g ⟨w j, hj j⟩, fun j => ?_⟩
  change (e (w j)).val = _
  simpa only [a, dif_pos (hj j)] using he (w j) (hj j)

/-- Positive part of the sum in the first `m` slots of a permutation. -/
noncomputable def prefixPositive {n m : ℕ} (x : Fin n → ℝ) (h : m ≤ n) (π : Equiv.Perm (Fin n)) : ℝ :=
  max (∑ i : Fin m, x (π (i.castLE h))) 0

/-- Positive part of the sum of a word whose draws may repeat. -/
noncomputable def tuplePositive {A : Type*} {m : ℕ} (x : A → ℝ) (w : Fin m → A) : ℝ :=
  max (∑ j, x (w j)) 0

private theorem fixed_compressed_ge {n m : ℕ} (x : Fin n → ℝ) (h : m ≤ n) (f : Fin m → Fin m) :
    (𝔼 π : Equiv.Perm (Fin n), prefixPositive x h π) ≤
      𝔼 π : Equiv.Perm (Fin n), tuplePositive x (fun j => π ((f j).castLE h)) := by
  let F (π : Equiv.Perm (Fin n)) (j : Fin m) := x (π (j.castLE h))
  let G (π : Equiv.Perm (Fin n)) (η : Equiv.Perm (Fin m)) := tuplePositive (F π) (fun j => η (f j))
  have gmean (π : Equiv.Perm (Fin n)) :
      (𝔼 η : Equiv.Perm (Fin m), (∑ j : Fin m, F π (η (f j)))) = ∑ j : Fin m, F π j := by
    rw [Finset.expect_sum_comm]
    simp_rw [expect_perm_apply, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_mul_expect]
  have hpt (π : Equiv.Perm (Fin n)) : prefixPositive x h π ≤ 𝔼 η : Equiv.Perm (Fin m), G π η := by
    unfold prefixPositive
    apply max_le
    · change (∑ j : Fin m, F π j) ≤ _
      rw [← gmean]
      exact Finset.expect_le_expect fun η _ => le_max_left _ _
    · exact Finset.expect_nonneg fun η _ => le_max_right _ _
  have he (η : Equiv.Perm (Fin m)) : (𝔼 π : Equiv.Perm (Fin n), G π η) =
      𝔼 π : Equiv.Perm (Fin n), tuplePositive x (fun j => π ((f j).castLE h)) := by
    apply Fintype.expect_equiv (Equiv.mulRight (extendPrefix h η))
    intro π
    unfold G tuplePositive F
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change x (π ((η (f j)).castLE h)) = x (π (extendPrefix h η ((f j).castLE h)))
    rw [extendPrefix_apply]
  calc
    _ ≤ 𝔼 π : Equiv.Perm (Fin n), 𝔼 η : Equiv.Perm (Fin m), G π η :=
      Finset.expect_le_expect fun π _ => hpt π
    _ = (𝔼 η : Equiv.Perm (Fin m), 𝔼 π : Equiv.Perm (Fin n), G π η) := Finset.expect_comm _ _ _
    _ = _ := (Finset.expect_congr rfl (fun η _ => he η)).trans (Fintype.expect_const _)

/-- For a fixed repetition pattern, uniformly relabelling the repeated word
has positive-part mean at least that of an equally long prefix without replacement. -/
theorem fixed_word_ge_prefix {m n : ℕ} (x : Fin n → ℝ) (h : m ≤ n) (w : Fin m → Fin n) :
    (𝔼 π : Equiv.Perm (Fin n), prefixPositive x h π) ≤
      𝔼 π : Equiv.Perm (Fin n), tuplePositive x (fun j => π (w j)) := by
  obtain ⟨e, f, hrep⟩ := compress_word h w
  apply (fixed_compressed_ge x h f).trans_eq
  apply Fintype.expect_equiv (Equiv.mulRight e)
  intro π
  congr 1
  funext j
  exact congrArg π (hrep j).symm

/-- ABS-IID-SUBSET: convex comparison for the positive sum in one prefix.
The iid pattern is averaged over all functions from its slots to the label set. -/
theorem prefix_positive_le_iid {m n : ℕ} (x : Fin n → ℝ) (hm : 0 < m) (h : m ≤ n) :
    (𝔼 π : Equiv.Perm (Fin n), prefixPositive x h π) ≤
      𝔼 w : Fin m → Fin n, tuplePositive x w := by
  letI : Nonempty (Fin n) := ⟨⟨0, hm.trans_le h⟩⟩
  let G (w : Fin m → Fin n) (π : Equiv.Perm (Fin n)) := tuplePositive x (fun j => π (w j))
  calc
    _ ≤ 𝔼 w : Fin m → Fin n, 𝔼 π : Equiv.Perm (Fin n), G w π :=
      Finset.le_expect Finset.univ_nonempty fun w _ => fixed_word_ge_prefix x h w
    _ = (𝔼 π : Equiv.Perm (Fin n), 𝔼 w : Fin m → Fin n, G w π) := Finset.expect_comm _ _ _
    _ = _ := by
      have he (π : Equiv.Perm (Fin n)) : (𝔼 w : Fin m → Fin n, G w π) =
          𝔼 w : Fin m → Fin n, tuplePositive x w :=
        Fintype.expect_equiv ((Equiv.refl (Fin m)).arrowCongr π) _ _ (fun _ => rfl)
      exact (Finset.expect_congr rfl fun π _ => he π).trans (Fintype.expect_const _)

/-- Restricting a uniform iid word to its first slots again gives a uniform iid
word of that length; this is an actual product of finite sample spaces. -/
theorem iid_prefix_average {A : Type*} [Fintype A] [Nonempty A] {m n : ℕ}
    (h : m ≤ n) (f : (Fin m → A) → ℝ) :
    (𝔼 w : Fin n → A, f (fun j => w (j.castLE h))) = 𝔼 v : Fin m → A, f v := by
  let e₀ : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let e : (Fin n → A) ≃ ((Fin m → A) × (Fin (n - m) → A)) :=
    (e₀.symm.arrowCongr (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  calc
    _ = (𝔼 p : (Fin m → A) × (Fin (n - m) → A), f p.1) := by
      apply Fintype.expect_equiv e
      intro w
      congr 1
    _ = _ := by
      have hp := Finset.expect_product (Finset.univ : Finset (Fin m → A))
        (Finset.univ : Finset (Fin (n - m) → A)) (fun p => f p.1)
      rw [Finset.univ_product_univ] at hp
      refine hp.trans (Finset.expect_congr rfl fun u _ => ?_)
      exact Fintype.expect_const (f u)

end BFAbsolute.Prefix
