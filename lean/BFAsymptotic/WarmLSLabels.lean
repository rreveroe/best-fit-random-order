import BFAsymptotic.WarmLSRankScale

namespace BFAsymptotic.WarmSampling
open BFShared
open scoped Classical

noncomputable section

/-- One cross-group LS comparison, selected before the full label order. -/
structure LSInterface (I : Instance) (q : ℕ) where
  supply : Finset (Label I)
  demand : Finset (Label I)
  disjoint : Disjoint supply demand
  supplyCard : supply.card = q
  demandCard : demand.card = q
  fits : ∀ s ∈ supply, ∀ d ∈ demand, I.size s + I.size d ≤ 1

namespace LSInterface

variable {I : Instance} {q : ℕ} (G : LSInterface I q)

def stock : Finset (Label I) := G.supply ∪ G.demand

theorem stock_card : G.stock.card = q+q := by
  rw [stock,Finset.card_union_of_disjoint G.disjoint,G.supplyCard,G.demandCard]

def demandStock : Finset ↥G.stock := Finset.univ.filter fun d => d.val ∈ G.demand

theorem demandStock_card : G.demandStock.card = q := by
  unfold demandStock
  rw [subtype_filter_card G.stock (fun d => d ∈ G.demand)]
  have h : G.stock.filter (· ∈ G.demand) = G.demand := by
    ext a
    simp only [stock,Finset.mem_filter,Finset.mem_union]
    exact ⟨And.right,fun ha => ⟨Or.inr ha,ha⟩⟩
  rw [h,G.demandCard]

def order (π : Order I) : Fin (q+q) ≃ ↥G.stock := stockOrderN I G.stock G.stock_card π

def compare (π : Order I) : ℕ := bridgeMatch (demandPositions (G.order π) G.demandStock)

theorem mean_deficit : mean (fun π : Order I => (q:ℝ)-G.compare π) ≤ 12*Real.sqrt (1+(q:ℝ)) :=
  stock_balanced_deficit I G.stock q G.stock_card G.demandStock G.demandStock_card

/-- The comparison count is realized by an actual clock-respecting
matching of distinct supplied and reserved labels in each permutation. -/
theorem realized (π : Order I) :
    ∃ s d : Fin (G.compare π) ↪ Label I,
      (∀ j, s j ∈ G.supply ∧ d j ∈ G.demand ∧ π.symm (s j) < π.symm (d j) ∧
        I.size (s j)+I.size (d j) ≤ 1) := by
  let o := G.order π
  let P := demandPositions o G.demandStock
  obtain ⟨U,hU,f,hf⟩ := bridgeMatch_realized P
  have he : Fintype.card (Fin (G.compare π)) ≤ Fintype.card ↥U := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using hU
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let sc (j : Fin (G.compare π)) := (o (f (e j)).val).val
  let dc (j : Fin (G.compare π)) := (o (e j).val.val).val
  have hs : Function.Injective sc := by
    intro i j h
    exact e.injective (f.injective (Subtype.ext (o.injective (Subtype.ext h))))
  have hd : Function.Injective dc := by
    intro i j h
    exact e.injective (Subtype.ext (Subtype.ext (o.injective (Subtype.ext h))))
  refine ⟨⟨sc,hs⟩,⟨dc,hd⟩,?_⟩
  intro j
  have hp : (e j).val.val ∈ P := (e j).val.property
  have hnot : (f (e j)).val ∉ P := Finset.mem_compl.mp (f (e j)).property
  have hs' : sc j ∈ G.supply := by
    have hnd : sc j ∉ G.demand := by
      intro h
      exact hnot ((demandPositions_mem o G.demandStock _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact (Finset.mem_union.mp (o (f (e j)).val).property).resolve_right hnd
  have hd' : dc j ∈ G.demand := (Finset.mem_filter.mp ((demandPositions_mem o G.demandStock _).mp hp)).2
  exact ⟨hs',hd',stockOrderN_strict I G.stock G.stock_card π (hf (e j)),G.fits _ hs' _ hd'⟩

end LSInterface

end
end BFAsymptotic.WarmSampling
