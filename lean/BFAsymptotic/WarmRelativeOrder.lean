import BFAsymptotic.WarmBalancedInterface
import BFShared.Projection

namespace BFAsymptotic.WarmSampling
open BFShared
open scoped Classical

noncomputable section

private theorem project_length (I : Instance) (S : Finset (Label I)) (π : Order I) :
    (project I S π).length = S.card := by
  let e := (List.Nodup.getEquiv (project I S π) (project_nodup I S π)).trans
    (Equiv.subtypeEquivRight (mem_project I S π))
  simpa using Fintype.card_congr e

/-- The relative order on a fixed stock, not a conditioning on any
output of Best Fit. Used only for comparator label orders. -/
def stockOrder (I : Instance) (S : Finset (Label I)) (π : Order I) : Fin S.card ≃ ↥S :=
  (finCongr (project_length I S π).symm).trans
    ((List.Nodup.getEquiv (project I S π) (project_nodup I S π)).trans
      (Equiv.subtypeEquivRight (mem_project I S π)))

theorem stockOrder_list (I : Instance) (S : Finset (Label I)) (π : Order I) :
    List.ofFn (fun i => (stockOrder I S π i).val) = project I S π := by
  apply List.ext_getElem (by simp [project_length])
  intros
  simp only [List.getElem_ofFn]
  rfl

private theorem stockOrder_inj_list (I : Instance) (S : Finset (Label I)) (u v : Fin S.card ≃ ↥S)
    (h : List.ofFn (fun i => (u i).val) = List.ofFn (fun i => (v i).val)) : u = v := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have h₁ := congrArg (fun l : List (Label I) => l[i.val]?) h
  simpa [i.isLt] using h₁

private theorem stockOrder_fiber (I : Instance) (S : Finset (Label I)) (u : Fin S.card ≃ ↥S) :
    Fintype.card {π : Order I // stockOrder I S π = u} = I.n.factorial/S.card.factorial := by
  let w := List.ofFn (fun i => (u i).val)
  have hw : w.Nodup := List.nodup_ofFn_ofInjective (fun a b h => u.injective (Subtype.ext h))
  have hm (i : Label I) : i ∈ w ↔ i ∈ S := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩; exact (u j).property
    · intro h
      obtain ⟨j,hj⟩ := u.surjective ⟨i,h⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  have hFib (π : Order I) : stockOrder I S π = u ↔ project I S π = w := by
    constructor
    · intro h; rw [← stockOrder_list I S π,h]
    · intro h; exact stockOrder_inj_list I S _ _ ((stockOrder_list I S π).trans h)
  exact (Fintype.card_congr (Equiv.subtypeEquivRight hFib)).trans (project_fiber_card I S w hw hm)

/-- Any function of one *pre-fixed* stock order has the uniform average
of its relative label permutations in the actual full uniform order. -/
theorem stockOrder_mean (I : Instance) (S : Finset (Label I)) (f : (Fin S.card ≃ ↥S) → ℝ) :
    mean (fun π : Order I => f (stockOrder I S π)) = mean f := by
  let e := stockOrder I S
  let y := e (Equiv.refl _)
  let c := Fintype.card {π : Order I // e π = y}
  have hc : 0 < c := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,rfl⟩⟩
  exact uniform_mean_of_constant_fibers e c hc (fun w => (stockOrder_fiber I S w).trans (stockOrder_fiber I S y).symm) f

/-- Relative order is strictly increasing on the original arrival clock
when expressed in the inverse of the shared permutation. -/
theorem stockOrder_strict_clock (I : Instance) (S : Finset (Label I)) (π : Order I) :
    StrictMono (fun j => π.symm (stockOrder I S π j).val) := by
  have hsub : List.Sublist (project I S π) (word I π) := List.filter_sublist
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let g := finCongr (project_length I S π).symm
  let h := finCongr (show (word I π).length = I.n from by simp [word])
  have he (j : Fin S.card) : π.symm (stockOrder I S π j).val = h (f (g j)) := by
    have hp : (stockOrder I S π j).val = (project I S π).get (g j) := rfl
    rw [hp,hf]
    have hword : (word I π).get (f (g j)) = π (h (f (g j))) := by
      simp [word,h,List.get_eq_getElem]
      rfl
    rw [hword,π.symm_apply_apply]
  intro i j hij
  change π.symm (stockOrder I S π i).val < π.symm (stockOrder I S π j).val
  rw [he,he]
  have h₁ : g i < g j := hij
  exact f.strictMono h₁

/-- Isometric reindexing of the fixed projected stock, useful when its
cardinality is the sum of the two full rank groups. -/
def stockOrderN (I : Instance) (S : Finset (Label I)) {N : ℕ} (h : S.card = N) (π : Order I) : Fin N ≃ ↥S :=
  (finCongr h.symm).trans (stockOrder I S π)

theorem stockOrderN_strict (I : Instance) (S : Finset (Label I)) {N : ℕ} (h : S.card = N) (π : Order I) :
    StrictMono (fun j => π.symm (stockOrderN I S h π j).val) := by
  intro i j hij
  exact stockOrder_strict_clock I S π (show (finCongr h.symm) i < (finCongr h.symm) j from hij)

theorem stockOrderN_mean (I : Instance) (S : Finset (Label I)) {N : ℕ} (h : S.card = N)
    (stat : (Fin N ≃ ↥S) → ℝ) : mean (fun π : Order I => stat (stockOrderN I S h π)) = mean stat := by
  let e : (Fin S.card ≃ ↥S) ≃ (Fin N ≃ ↥S) :=
    ⟨fun s => (finCongr h.symm).trans s,fun s => (finCongr h).trans s,by intro s; ext j; rfl,by intro s; ext j; rfl⟩
  exact (stockOrder_mean I S (fun s => stat (e s))).trans (mean_comp e stat)

def demandPositions {N : ℕ} {X : Type*} [DecidableEq X] (order : Fin N ≃ X) (D : Finset X) : Finset (Fin N) :=
  D.map order.symm.toEmbedding

@[simp] theorem demandPositions_mem {N : ℕ} {X : Type*} [DecidableEq X] (order : Fin N ≃ X) (D : Finset X) (j : Fin N) :
    j ∈ demandPositions order D ↔ order j ∈ D := by simp [demandPositions]

/-- Expected loss for a pre-fixed pair of full groups in the actual shared
uniform label permutation, independently of all labels outside the stock. -/
theorem stock_balanced_deficit (I : Instance) (S : Finset (Label I)) (q : ℕ) (h : S.card = q+q)
    (D : Finset ↥S) (hD : D.card = q) :
    mean (fun π : Order I => (q:ℝ)-bridgeMatch (demandPositions (stockOrderN I S h π) D)) ≤
      12*Real.sqrt (1+(q:ℝ)) := by
  let ref := stockOrderN I S h (Equiv.refl _)
  let R := demandPositions ref D
  have hr : R.card = q := by simp [R,demandPositions,hD]
  let e : Equiv.Perm (Fin (q+q)) ≃ (Fin (q+q) ≃ ↥S) :=
    ⟨fun π => π.trans ref,fun o => o.trans ref.symm,by intro π; ext j; simp,by intro o; ext j; simp⟩
  rw [stockOrderN_mean I S h (fun o => (q:ℝ)-bridgeMatch (demandPositions o D)),
    ← mean_comp e (fun o => (q:ℝ)-bridgeMatch (demandPositions o D))]
  have hm (π : Equiv.Perm (Fin (q+q))) : demandPositions (e π) D = permutedSet π R := by
    ext j
    simp [R,e]
  simp only [hm]
  exact balanced_interface_mean q R hr

end
end BFAsymptotic.WarmSampling
