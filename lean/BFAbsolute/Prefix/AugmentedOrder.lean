import BFAbsolute.Prefix.WithoutReplacement
import BFAbsolute.Prefix.Clip

namespace BFAbsolute.Prefix

open BFShared
open scoped BigOperators

/-- The original labels occupy the first `n` indices; the other `v` labels are
formal coordinates of an increment vector. There is no augmented BF instance. -/
def realLabel {n v : ℕ} (i : Fin (n + v)) : Option (Fin n) :=
  if hi : i.val < n then some ⟨i.val, hi⟩ else none

def realIn {n : ℕ} (v : ℕ) (i : Fin n) : Fin (n + v) := i.castLE (Nat.le_add_right n v)

@[simp] theorem realLabel_realIn {n v : ℕ} (i : Fin n) : realLabel (realIn v i) = some i := by
  simp [realLabel, realIn, i.isLt]

theorem realLabel_eq_some_iff {n v : ℕ} (i : Fin (n + v)) (j : Fin n) :
    realLabel i = some j ↔ i = realIn v j := by
  constructor
  · intro h
    unfold realLabel at h
    split at h
    · exact Fin.ext (congrArg (fun a : Fin n => a.val) (Option.some.inj h))
    · contradiction
  · rintro rfl
    simp

/-- Keep only real labels, in the order in which they occur. -/
def realWord {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) : List (Fin n) :=
  (List.ofFn (fun j => σ j)).filterMap realLabel

private theorem realWord_nodup {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) : (realWord σ).Nodup := by
  apply (List.nodup_ofFn_ofInjective σ.injective).filterMap
  intro a b j ha hb
  change realLabel a = some j at ha
  change realLabel b = some j at hb
  exact ((realLabel_eq_some_iff a j).mp ha).trans ((realLabel_eq_some_iff b j).mp hb).symm

private theorem mem_realWord {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) (i : Fin n) : i ∈ realWord σ := by
  have h : realIn v i ∈ List.ofFn (fun j => σ j) :=
    List.mem_ofFn.mpr ⟨σ.symm (realIn v i), σ.apply_symm_apply (realIn v i)⟩
  exact List.mem_filterMap.mpr ⟨realIn v i, h, realLabel_realIn i⟩

private def realWordEquiv {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) : Fin (realWord σ).length ≃ Fin n :=
  List.Nodup.getEquivOfForallMemList _ (realWord_nodup σ) (mem_realWord σ)

@[simp] theorem realWord_length {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) : (realWord σ).length = n := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (realWordEquiv σ)

/-- Deleting virtual labels yields a permutation of the original labels. -/
def realOrder {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) : Equiv.Perm (Fin n) :=
  (finCongr (realWord_length σ).symm).trans (realWordEquiv σ)

@[simp] theorem ofFn_realOrder {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) :
    List.ofFn (fun j => realOrder σ j) = realWord σ := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_ofFn, realOrder, Equiv.trans_apply, realWordEquiv,
    List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem]
  rfl

private theorem realLabel_relabel {n v : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin (n + v)) :
    realLabel (extendPrefix (Nat.le_add_right n v) τ i) = (realLabel i).map τ := by
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have he : i = realIn v j := Fin.ext rfl
    rw [he]
    change realLabel (extendPrefix (Nat.le_add_right n v) τ (j.castLE _)) = (realLabel (realIn v j)).map τ
    rw [extendPrefix_apply]
    change realLabel (realIn v (τ j)) = _
    simp
  · have he : extendPrefix (Nat.le_add_right n v) τ i = i :=
      τ.extendDomain_apply_not_subtype (prefixSlots (Nat.le_add_right n v)) (b := i) (show ¬ i.val < n from hi)
    rw [he]
    simp [realLabel, hi]

private theorem realOrder_relabel {n v : ℕ} (σ : Equiv.Perm (Fin (n + v))) (τ : Equiv.Perm (Fin n)) :
    realOrder (σ.trans (extendPrefix (Nat.le_add_right n v) τ)) = (realOrder σ).trans τ := by
  have h (l : List (Fin (n + v))) :
      (l.map (extendPrefix (Nat.le_add_right n v) τ)).filterMap realLabel = (l.filterMap realLabel).map τ := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.filterMap_cons, realLabel_relabel, ih]
      cases realLabel a <;> rfl
  have hword : realWord (σ.trans (extendPrefix (Nat.le_add_right n v) τ)) = (realWord σ).map τ := by
    unfold realWord
    rw [← h, List.map_ofFn]
    rfl
  apply Equiv.ext
  apply congrFun (List.ofFn_injective ?_)
  calc
    List.ofFn (fun j => realOrder (σ.trans (extendPrefix (Nat.le_add_right n v) τ)) j) = _ := ofFn_realOrder _
    _ = (realWord σ).map τ := hword
    _ = List.ofFn (fun j => (realOrder σ).trans τ j) := by rw [← ofFn_realOrder σ, List.map_ofFn]; rfl

/-- ABS-AUG-PROJ: projection of the uniform augmented permutation has exactly
the original uniform law, expressed for every real-valued observable. -/
theorem realOrder_uniform (n v : ℕ) (F : Equiv.Perm (Fin n) → ℝ) :
    (𝔼 σ : Equiv.Perm (Fin (n + v)), F (realOrder σ)) = 𝔼 π : Equiv.Perm (Fin n), F π := by
  have hs (τ : Equiv.Perm (Fin n)) : (𝔼 σ : Equiv.Perm (Fin (n + v)), F ((realOrder σ).trans τ)) =
      𝔼 σ : Equiv.Perm (Fin (n + v)), F (realOrder σ) := by
    apply Fintype.expect_equiv (Equiv.mulLeft (extendPrefix (Nat.le_add_right n v) τ))
    intro σ
    exact congrArg F (realOrder_relabel σ τ).symm
  have ht (σ : Equiv.Perm (Fin (n + v))) : (𝔼 τ : Equiv.Perm (Fin n), F ((realOrder σ).trans τ)) =
      𝔼 π : Equiv.Perm (Fin n), F π := Fintype.expect_equiv (Equiv.mulRight (realOrder σ)) _ _ (fun _ => rfl)
  calc
    _ = (𝔼 _τ : Equiv.Perm (Fin n), (𝔼 σ : Equiv.Perm (Fin (n + v)), F (realOrder σ))) := (Fintype.expect_const _).symm
    _ = (𝔼 τ : Equiv.Perm (Fin n), 𝔼 σ : Equiv.Perm (Fin (n + v)), F ((realOrder σ).trans τ)) :=
      Finset.expect_congr rfl fun τ _ => (hs τ).symm
    _ = (𝔼 σ : Equiv.Perm (Fin (n + v)), 𝔼 τ : Equiv.Perm (Fin n), F ((realOrder σ).trans τ)) := Finset.expect_comm _ _ _
    _ = _ := (Finset.expect_congr rfl fun σ _ => ht σ).trans (Fintype.expect_const _)

theorem realOrder_probability {n v : ℕ} (π : Equiv.Perm (Fin n)) :
    (𝔼 σ : Equiv.Perm (Fin (n + v)), (if realOrder σ = π then (1 : ℝ) else 0)) = 1 / (n.factorial : ℝ) := by
  rw [realOrder_uniform n v (fun τ => if τ = π then (1 : ℝ) else 0), Fintype.expect_eq_sum_div_card]
  simp [Fintype.card_perm]

end BFAbsolute.Prefix
