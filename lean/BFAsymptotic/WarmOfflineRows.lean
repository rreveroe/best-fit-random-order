import BFAsymptotic.WarmTripleCoefficient
import BFAsymptotic.WarmLSReserved
import BFAsymptotic.RestrictedBudget

namespace BFAsymptotic.WarmSampling
open BFShared
open scoped Classical

noncomputable section

abbrev SmallLabel (J : Instance) := {i : Label J // J.size i ≤ 1/2}
abbrev LargeLabel (J : Instance) := {i : Label J // 1/2 < J.size i}

def OfflineBudget (J : Instance) : ℕ := restrictedCost J Finset.univ

/-- Witness taken from an actual optimal restricted packing, not a
separate LP or a packing of rounded sizes. -/
structure OfflineRows (J : Instance) where
  a : ℕ
  b : ℕ
  reserved : Finset (Label J)
  ls : ReservedRows J a
  big : ∀ j, 1/2 < J.size (ls.big j)
  lit : ∀ j, J.size (ls.small j) ≤ 1/2
  keeps : ∀ j, ls.small j ∈ reserved
  sss : TripleRows (SmallLabel J) (fun i => J.size i.val) (fun i => i.val ∈ reserved) b
  a_le_large : a ≤ Fintype.card (LargeLabel J)
  sizes_disjoint : a+3*b ≤ Fintype.card (SmallLabel J)
  pack_count : 2*Fintype.card (LargeLabel J)+Fintype.card (SmallLabel J) ≤ 2*OfflineBudget J+a+b

private def fiber {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D) : Finset (Label J) :=
  Finset.univ.filter (fun i => f i = j)

private def rowL {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D) : Finset (Label J) :=
  (fiber J f j).filter (fun i => 1/2 < J.size i)

private def rowS {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D) : Finset (Label J) :=
  (fiber J f j).filter (fun i => J.size i ≤ 1/2)

private theorem row_counts {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D) :
    (rowL J f j).card+(rowS J f j).card = (fiber J f j).card := by
  simpa only [rowL,rowS,not_lt] using Finset.filter_card_add_filter_neg_card_eq_card (s := fiber J f j)
    (fun i => (1:ℝ)/2 < J.size i)

private theorem rowS_fiber {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D) :
    rowS J f j = (Finset.univ.filter (fun i : Label J => J.size i ≤ 1/2)).filter (fun i => f i = j) := by
  ext i
  simp [rowS,fiber,and_comm]

private theorem rowL_fiber {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D) :
    rowL J f j = (Finset.univ.filter (fun i : Label J => 1/2 < J.size i)).filter (fun i => f i = j) := by
  ext i
  simp [rowL,fiber,and_comm]

private theorem sum_rowS {D : ℕ} (J : Instance) (f : Label J → Fin D) :
    (∑ j, (rowS J f j).card) = Fintype.card (SmallLabel J) := by
  simp only [rowS_fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [SmallLabel,Fintype.card_subtype]

private theorem sum_rowL {D : ℕ} (J : Instance) (f : Label J → Fin D) :
    (∑ j, (rowL J f j).card) = Fintype.card (LargeLabel J) := by
  simp only [rowL_fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [LargeLabel,Fintype.card_subtype]

private theorem cap_pair {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D)
    (hs : ∑ i ∈ fiber J f j, J.size i ≤ 1)
    {a b : Label J} (ha : a ∈ fiber J f j) (hb : b ∈ fiber J f j) (hne : a ≠ b) :
    J.size a+J.size b ≤ 1 := by
  rw [← Finset.sum_pair hne (f := J.size)]
  have hsub : {a,b} ⊆ fiber J f j := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · simpa only [Finset.mem_singleton.mp hi] using hb
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (J.size_pos i).le)).trans hs

private theorem sorted_triple {D : ℕ} (J : Instance) (f : Label J → Fin D) (j : Fin D)
    (hs : ∑ i ∈ fiber J f j, J.size i ≤ 1) (h : (rowS J f j).card = 3) :
    ∃ e : Fin 3 ≃ ↥(rowS J f j),
      Monotone (fun i => J.size (e i).val) ∧ J.size (e 0).val+J.size (e 1).val+J.size (e 2).val ≤ 1 := by
  let e := ((rowS J f j).equivFinOfCardEq h).symm
  obtain ⟨p,hp⟩ := exists_rank_sort 3 (fun i => J.size (e i).val)
  let g := p.trans e
  refine ⟨g,hp,?_⟩
  have he : ∑ i : Fin 3, J.size (g i).val = ∑ i ∈ rowS J f j, J.size i := by
    rw [Equiv.sum_comp g (fun i : ↥(rowS J f j) => J.size i.val),Finset.sum_coe_sort]
  rw [Fin.sum_univ_three] at he
  have hsub : rowS J f j ⊆ fiber J f j := Finset.filter_subset _ _
  have hc := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (J.size_pos i).le)).trans hs
  linarith only [he,hc]

/-- Extract all LS rows and all SSS rows simultaneously from the cost
witness. The reserve set is exactly the LS partners. -/
theorem offline_rows (J : Instance) : Nonempty (OfflineRows J) := by
  let D := OfflineBudget J
  obtain ⟨z,hz,hcap⟩ := (restricted_cost_spec J Finset.univ).1
  have his (i : Label J) : (z i).isSome = true := (hz i).2 (Finset.mem_univ _)
  let f (i : Label J) : Fin D := (z i).get (his i)
  have hf (i : Label J) : z i = some (f i) := (Option.some_get (his i)).symm
  have hrow (j : Fin D) : (Finset.univ.filter (fun i => z i = some j)) = fiber J f j := by
    ext i
    simp [fiber,hf]
  have hp (j : Fin D) : ∑ i ∈ fiber J f j, J.size i ≤ 1 := by rw [← hrow]; exact (hcap j).1
  have hc (j : Fin D) := (restricted_count_iff J (fiber J f j)).mp (by rw [← hrow]; exact (hcap j).2)
  let A := Finset.univ.filter (fun j : Fin D => (rowL J f j).card = 1 ∧ (rowS J f j).card = 1)
  let B := Finset.univ.filter (fun j : Fin D => (rowS J f j).card = 3)
  let ea := (A.equivFin).symm
  let eb := (B.equivFin).symm
  let l (i : Fin A.card) := (ea i).val
  let t (i : Fin B.card) := (eb i).val
  have hl (i : Fin A.card) : (rowL J f (l i)).card = 1 ∧ (rowS J f (l i)).card = 1 :=
    (Finset.mem_filter.mp (ea i).property).2
  have ht (i : Fin B.card) : (rowS J f (t i)).card = 3 := (Finset.mem_filter.mp (eb i).property).2
  let bg (i : Fin A.card) := (((rowL J f (l i)).equivFinOfCardEq (hl i).1).symm 0).val
  let sm (i : Fin A.card) := (((rowS J f (l i)).equivFinOfCardEq (hl i).2).symm 0).val
  have hbg (i : Fin A.card) : f (bg i) = l i ∧ 1/2 < J.size (bg i) := by simpa [rowL,fiber] using
    (((rowL J f (l i)).equivFinOfCardEq (hl i).1).symm 0).property
  have hsm (i : Fin A.card) : f (sm i) = l i ∧ J.size (sm i) ≤ 1/2 := by simpa [rowS,fiber] using
    (((rowS J f (l i)).equivFinOfCardEq (hl i).2).symm 0).property
  have li : Function.Injective l := fun _ _ h => ea.injective (Subtype.ext h)
  have ti : Function.Injective t := fun _ _ h => eb.injective (Subtype.ext h)
  have sep (i j : Fin A.card) : bg i ≠ sm j := by
    intro he
    exact (not_lt_of_ge (hsm j).2) (he ▸ (hbg i).2)
  let LS : ReservedRows J A.card := ⟨⟨bg,fun i j he => li ((hbg i).1.symm.trans ((congrArg f he).trans (hbg j).1))⟩,
    ⟨sm,fun i j he => li ((hsm i).1.symm.trans ((congrArg f he).trans (hsm j).1))⟩,sep,
    fun i => cap_pair J f (l i) (hp _) (by simp [fiber,(hbg i).1]) (by simp [fiber,(hsm i).1]) (sep i i)⟩
  let reserve := Finset.univ.map LS.small
  choose e he using fun j : Fin B.card => sorted_triple J f (t j) (hp _) (ht j)
  let trip (q : Fin B.card × Fin 3) : SmallLabel J :=
    ⟨(e q.1 q.2).val,(Finset.mem_filter.mp (e q.1 q.2).property).2⟩
  have ftrip (q : Fin B.card × Fin 3) : f (trip q).val = t q.1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (e q.1 q.2).property).1).2
  let T : TripleRows (SmallLabel J) (fun i => J.size i.val) (fun i => i.val ∈ reserve) B.card := {
    labels := ⟨trip,by
      rintro ⟨i,j⟩ ⟨r,v⟩ heq
      have hf' := congrArg (fun x : SmallLabel J => f x.val) heq
      have h₁ : i = r := ti ((ftrip (i,j)).symm.trans (hf'.trans (ftrip (r,v))))
      subst r
      exact Prod.ext rfl ((e i).injective (Subtype.ext (congrArg (fun x : SmallLabel J => x.val) heq)))⟩
    order₁ := fun i => (he i).1 (by decide : (0:Fin 3) ≤ 1)
    order₂ := fun i => (he i).1 (by decide : (1:Fin 3) ≤ 2)
    cap := fun i => (he i).2
    free := by
      intro q hq
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hq
      have hEq : l i = t q.1 := (hsm i).1.symm.trans ((congrArg f hi).trans (ftrip q))
      have hOne := (hl i).2
      rw [hEq,ht] at hOne
      omega }
  refine ⟨⟨A.card,B.card,reserve,LS,fun i => (hbg i).2,fun i => (hsm i).2,fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,
    T,?_,?_,?_⟩⟩
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun i : Fin A.card => (⟨bg i,(hbg i).2⟩ : LargeLabel J))
      (fun i j h => LS.big.injective (congrArg (fun x : LargeLabel J => x.val) h))
  · let into (p : Fin A.card ⊕ (Fin B.card × Fin 3)) : SmallLabel J :=
      p.elim (fun i => ⟨sm i,(hsm i).2⟩) trip
    have hin : Function.Injective into := by
      intro p q heq
      cases p with
      | inl i =>
        cases q with
        | inl j => exact congrArg Sum.inl (LS.small.injective (congrArg Subtype.val heq))
        | inr j => exact False.elim (T.free j (by
            change (trip j).val ∈ reserve
            exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val heq⟩))
      | inr i =>
        cases q with
        | inl j => exact False.elim (T.free i (by
            change (trip i).val ∈ reserve
            exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val heq.symm⟩))
        | inr j => exact congrArg Sum.inr (T.labels.injective heq)
    simpa [Fintype.card_sum,Fintype.card_prod,Nat.mul_comm] using Fintype.card_le_of_injective _ hin
  · let ai (j : Fin D) : ℕ := if j ∈ A then 1 else 0
    let bi (j : Fin D) : ℕ := if j ∈ B then 1 else 0
    have hi (j : Fin D) : 2*(rowL J f j).card+(rowS J f j).card ≤ 2+ai j+bi j := by
      have hs := row_counts J f j
      have ha : j ∈ A ↔ (rowL J f j).card = 1 ∧ (rowS J f j).card = 1 := by simp [A]
      have hb : j ∈ B ↔ (rowS J f j).card = 3 := by simp [B]
      have hh := hc j
      change ((rowL J f j).card = 0 ∧ (fiber J f j).card ≤ 3) ∨
        ((rowL J f j).card = 1 ∧ (fiber J f j).card ≤ 2) at hh
      by_cases h₁ : j ∈ A <;> by_cases h₂ : j ∈ B
      · have hp := (ha.mp h₁).2
        have hq := hb.mp h₂
        omega
      · obtain ⟨h₃,h₄⟩ := ha.mp h₁
        simp [ai,bi,h₁,h₂,h₃,h₄]
      · have ht := hb.mp h₂
        have hl : (rowL J f j).card = 0 := by omega
        simp [ai,bi,h₁,h₂,ht,hl]
      · have ht := mt hb.mpr h₂
        have hl := mt ha.mpr h₁
        simp only [ai,bi,if_neg h₁,if_neg h₂]
        omega
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
    have hA : (∑ j, ai j) = A.card := by simp [ai]
    have hB : (∑ j, bi j) = B.card := by simp [bi]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_rowL,sum_rowS] at h
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hA,hB] at h
    have h' : 2*Fintype.card (LargeLabel J)+Fintype.card (SmallLabel J) ≤ D*2+A.card+B.card := h
    rwa [Nat.mul_comm D 2] at h'

/-- The original SS coefficient for the actual optimal witness. Its empty
case is disjoint: there are no rows when the small stock is empty. -/
theorem OfflineRows.kappa_lower (J : Instance) (O : OfflineRows J) (hs : 0 < Fintype.card (SmallLabel J)) :
    6*((O.b:ℝ)/Fintype.card (SmallLabel J))^2 ≤ ssKappa (fun i : SmallLabel J => J.size i.val) (fun i => i.val ∈ O.reserved) :=
  triple_kappa_lower hs O.sss

end
end BFAsymptotic.WarmSampling
