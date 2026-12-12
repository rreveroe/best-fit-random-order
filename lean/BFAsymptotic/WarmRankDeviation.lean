import BFAsymptotic.WarmPopulationMax
import Mathlib.Data.List.Sort

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

/-- Sort actual labels, keeping all duplicates. The comparison is not
required to be strict, so equal scores need no separation assumption. -/
theorem exists_rank_sort (n : ℕ) (score : Fin n → ℝ) :
    ∃ e : Equiv.Perm (Fin n), Monotone (score ∘ e) := by
  let cmp (a b : Fin n) : Bool := decide (score a ≤ score b)
  let l := (List.finRange n).mergeSort cmp
  have hperm : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hlen : l.length = n := hperm.length_eq.trans (by simp)
  have hn : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hp : l.Pairwise (fun a b => cmp a b) :=
    List.sorted_mergeSort (le := cmp) (fun a b c h₁ h₂ => decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
      (fun a b => by rcases le_total (score a) (score b) with h | h <;> simp [cmp,h]) _
  let g := List.Nodup.getEquiv l hn
  let f (i : Fin n) := (g (finCongr hlen.symm i)).val
  have hf : Function.Injective f := fun a b h => (finCongr hlen.symm).injective (g.injective (Subtype.ext h))
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
  refine ⟨e,fun i j hij => ?_⟩
  rcases lt_or_eq_of_le hij with h | rfl
  · have hi : i.val < l.length := by rw [hlen]; exact i.isLt
    have hj : j.val < l.length := by rw [hlen]; exact j.isLt
    have hh := List.pairwise_iff_getElem.mp hp i.val j.val hi hj h
    exact of_decide_eq_true hh
  · exact le_rfl

/-- On sorted ranks a weak or strict lower threshold is exactly a prefix,
including all or none of the tie at the threshold. -/
theorem downset_prefix (n : ℕ) (P : Fin n → Prop) (h : ∀ i j, i ≤ j → P j → P i) :
    ∃ k ≤ n, ∀ i : Fin n, P i ↔ i.val < k := by
  let Q := Finset.univ.filter P
  by_cases hq : Q.Nonempty
  · let j := Q.max' hq
    have hm := Q.max'_mem hq
    have hp := (Finset.mem_filter.mp hm).2
    refine ⟨j.val+1,Nat.succ_le_of_lt j.isLt,fun i => ?_⟩
    exact ⟨fun hi => Nat.lt_succ_of_le (show i.val ≤ j.val from Q.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)),
      fun hi => h i j (show i.val ≤ j.val from Nat.le_of_lt_succ hi) hp⟩
  · exact ⟨0,Nat.zero_le _,fun i => ⟨fun hi => (hq ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim,fun h => (Nat.not_lt_zero _ h).elim⟩⟩

private theorem filter_map_card {n : ℕ} (e : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (P : Fin n → Prop) :
    ((R.map e.toEmbedding).filter P).card = (R.filter (fun i => P (e i))).card := by
  have h : (R.map e.toEmbedding).filter P = (R.filter (fun i => P (e i))).map e.toEmbedding := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hj⟩
      exact ⟨i,⟨hi,hj⟩,rfl⟩
    · rintro ⟨i,⟨hi,hp⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hp⟩
  rw [h,Finset.card_map]

/-- Count discrepancy, before division by the number of sampled labels.
A subdistribution is obtained by giving reserved labels a sentinel score
above every threshold, not by conditioning on being unreserved. -/
def thresholdDeviation {n : ℕ} (cut : ℝ → ℝ → Prop) (score : Fin n → ℝ) (r : ℕ) (R : Finset (Fin n)) : ℝ :=
  sSup (Set.range fun z : ℝ => |((R.filter (fun i => cut (score i) z)).card:ℝ)-
    ((Finset.univ.filter fun i : Fin n => cut (score i) z).card:ℝ)*((r:ℝ)/n)|)

set_option maxHeartbeats 1500000 in
/-- Uniform r-subset discrepancy, simultaneous over all thresholds. This
underlies the remaining-label CDF and the unreserved-label sub-CDF. It
contains neither the number of distinct sizes nor a positive lower bound
on the conditional small-label mass. -/
theorem threshold_deviation_mean {n r : ℕ} (hn : 0 < n) (R : Finset (Fin n)) (hr : R.card = r)
    (score : Fin n → ℝ) (cut : ℝ → ℝ → Prop)
    (hcut : ∀ x y z, x ≤ y → cut y z → cut x z) :
    mean (fun π : Equiv.Perm (Fin n) => thresholdDeviation cut score r (permutedSet π R)) ≤ 6*Real.sqrt (1+(r:ℝ)) := by
  obtain ⟨e,he⟩ := exists_rank_sort n score
  let mapπ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨fun π => e.trans π,fun π => e.symm.trans π,by intro π; ext i; simp,by intro π; ext i; simp⟩
  have ht (π : Equiv.Perm (Fin n)) : thresholdDeviation cut score r (permutedSet π R) ≤ populationPeak r (permutedSet (mapπ π) R) := by
    unfold thresholdDeviation
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    obtain ⟨k,hk,hiff⟩ := downset_prefix n (fun j => cut (score (e j)) z) (fun i j hij => hcut _ _ _ (he hij))
    have hsub : ((permutedSet π R).filter fun i => cut (score i) z).card = prefixCount (permutedSet (mapπ π) R) k := by
      have hs : permutedSet π R = (permutedSet (mapπ π) R).map e.toEmbedding := by
        ext i
        simp only [permuted_mem,Finset.mem_map,Equiv.toEmbedding_apply]
        constructor
        · exact fun hi => ⟨e.symm i,by simpa [mapπ] using hi,e.apply_symm_apply i⟩
        · rintro ⟨j,hj,rfl⟩
          exact hj
      rw [hs,filter_map_card,prefixCount]
      congr 1
      ext i
      simp [hiff]
    have hfull : ((Finset.univ : Finset (Fin n)).filter (fun i => cut (score i) z)).card = k := by
      have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.map e.toEmbedding := by ext i; simp
      rw [hu,filter_map_card]
      have hf : ((Finset.univ : Finset (Fin n)).filter (fun i => cut (score (e i)) z)) =
          Finset.univ.filter (fun i => i.val < k) := by ext i; simp [hiff]
      rw [hf,prefix_indices_card n k hk]
    dsimp only
    rw [hsub,hfull]
    exact prefix_le_populationPeak _ ⟨k,Nat.lt_succ_of_le hk⟩
  calc
    _ ≤ mean (fun π => populationPeak r (permutedSet (mapπ π) R)) := mean_mono ht
    _ = mean (fun π => populationPeak r (permutedSet π R)) :=
      mean_comp mapπ (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π R))
    _ ≤ _ := population_peak_mean n r hn R hr

end
end BFAsymptotic.WarmSampling
