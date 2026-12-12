import BFAbsolute.Head.DosaSgallParityAuditRegular
import BFAbsolute.Head.DosaSgallStructureD3
import BFAbsolute.Head.DosaSgallStructureCase2

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

/-- The number of untouched, nonterminal incoming edges when two distinct
incoming edges have been replaced. If the later replacement is terminal,
only one earlier edge is lost. -/
theorem parity_untouched_earlier_count {n : ℕ} (i j : Fin n) (hij : i < j) :
    let T := ((Finset.univ.erase i).erase j).filter (fun k => k.succ ≠ Fin.last n)
    n ≤ T.card + 3 ∧ (j.succ = Fin.last n → n = T.card + 2) := by
  classical
  dsimp only
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.ne.symm]
  have hS : S.card + 2 = n := by
    have hi' := Finset.card_erase_add_one (Finset.mem_univ i)
    have hj' := Finset.card_erase_add_one hj
    simp only [Finset.card_univ, Fintype.card_fin] at hi'
    change S.card + 1 = _ at hj'
    omega
  let ℓ : Fin n := ⟨n-1, by have := j.isLt; omega⟩
  have hℓ : ℓ.succ = Fin.last n := by
    apply Fin.ext
    change n-1+1=n
    have := j.isLt
    omega
  have he : S.filter (fun k => k.succ ≠ Fin.last n) = S.erase ℓ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    have hk : k.succ = Fin.last n ↔ k = ℓ := by
      rw [← hℓ]
      constructor
      · intro h
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      · rintro rfl; rfl
    simp only [ne_eq, hk, and_comm]
  change n ≤ (S.filter _).card + 3 ∧ _
  rw [he]
  constructor
  · by_cases hm : ℓ ∈ S
    · have := Finset.card_erase_add_one hm
      omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  · intro h
    have he' : j = ℓ := Fin.ext (Nat.succ.inj (congrArg Fin.val (h.trans hℓ.symm)))
    have hnot : ℓ ∉ S := by rw [← he']; exact Finset.notMem_erase _ _
    rw [Finset.erase_eq_of_notMem hnot]
    omega

private theorem parity_medium_sum_size {B : Fin (bins I π)}
    (hNoSmall : receipts I π B.val I.n = d1Medium I π B) :
    (∑ t ∈ d1Medium I π B, I.size (π t)) = bfLoad I π B := by
  rw [← hNoSmall, bfLoad, load_eq_sum_receipts I π _ _ le_rfl]

/-- Sum the four actual non-small refusal inequalities. -/
theorem parity_rank4_refusal_volume {P B : Fin (bins I π)} {u v : Fin I.n}
    (h : D1Edge I π P B u v) (hRank : (d1Medium I π B).card = 4)
    (hNoSmall : receipts I π B.val I.n = d1Medium I π B) :
    4 ≤ 4 * bfLoad I π P + bfLoad I π B := by
  have hsum := Finset.sum_le_sum (s := d1Medium I π B) (f := fun _ => 1 - bfLoad I π P)
    (g := fun t => I.size (π t)) (fun _ ht => (d1_medium_refusal h ht).2.le)
  rw [parity_medium_sum_size hNoSmall] at hsum
  simp only [Finset.sum_const, hRank, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith only [hsum]

/-- In a no-small rank-four successor, its actual retained bonus gives the
sharper volume-dependent price for the OPT-17 light-terminal case. -/
theorem parity_rank4_actual_volume_charge {P B : Fin (bins I π)} {u v : Fin I.n}
    (h : D1Edge I π P B u v) (hRank : (d1Medium I π B).card = 4)
    (hNoSmall : receipts I π B.val I.n = d1Medium I π B)
    (d₀ f₁ : Option (Label I)) (E : Finset (Fin I.n)) (hE : Disjoint (receipts I π B.val I.n) E) :
    1 + (3/10) * (bfLoad I π B - 2/3) ≤ (6/5) * bfLoad I π P + retainedBonus I π d₀ f₁ E B := by
  classical
  let R := d1Medium I π B
  let size (a : Fin I.n) := I.size (π a)
  have hv := parity_medium_sum_size hNoSmall
  have hle (a : Fin I.n) (ha : a ∈ R) : size a ≤ 1/3 := by
    have h3 : (R.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, show R.card = 4 from hRank]
    have hsum : (1/2 : ℝ) ≤ ∑ t ∈ R.erase a, size t := by
      have hh := Finset.sum_le_sum (s := R.erase a) (f := fun _ => (1/6 : ℝ)) (g := size)
        (fun b hb => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb : b ∈ d1Medium I π B)).2.le)
      norm_num [h3] at hh
      exact hh
    have he := Finset.sum_erase_add R size ha
    change (∑ a ∈ R, size a) = bfLoad I π B at hv
    linarith only [hsum, he, hv, h.right_common]
  have hbonus : (3/5) * bfLoad I π B - 2/5 ≤ retainedBonus I π d₀ f₁ E B := by
    have hh := Finset.sum_le_sum (s := R) (f := fun t => (3/5 : ℝ) * (size t - 1/6))
      (g := fun t => modifiedBonus I.size d₀ f₁ (π t)) (by
        intro a ha
        have hfloor : (3/5) * (size a - 1/6) ≤ bonusFloor (size a) := by
          unfold bonusFloor
          exact (le_min (by linarith only [hle a ha]) le_rfl).trans (le_max_right _ _)
        exact hfloor.trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π a)).le))
    change (∑ a ∈ R, size a) = bfLoad I π B at hv
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hv, Finset.sum_const, nsmul_eq_mul,
      show R.card = 4 from hRank] at hh
    have he : receipts I π B.val I.n \ E = receipts I π B.val I.n := by
      ext t
      exact ⟨fun ht => (Finset.mem_sdiff.mp ht).1,
        fun ht => Finset.mem_sdiff.mpr ⟨ht, Finset.disjoint_left.mp hE ht⟩⟩
    unfold retainedBonus
    rw [he, hNoSmall]
    norm_num at hh
    linarith only [hh]
  have hR := parity_rank4_refusal_volume h hRank hNoSmall
  linarith only [hR,hbonus]

namespace ClassSelection

variable (s : ClassSelection I π)

/-- The actual OPT-17 light-terminal chain cannot have five earlier
rank-four successors, including before any two charges are replaced. -/
theorem parity_opt17_rank_four_bound {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hPairs : s.AdjacentClassPairs) (hf : s.freakyBins = ∅)
    (hk : opt I = 17) (hb : bins I π = 29) (hH : s.hBins.card = opt I)
    {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1/2 ≤ bfLoad I π (s.regularChain hc (Fin.last n)))
    (hlight : bfLoad I π (s.regularChain hc (Fin.last n)) = 2/3 - 2*x) :
    (d2Rank4 (s.regularChain hc).toEmbedding ∅ none).card ≤ 4 := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let V := s.bigBins ∪ s.regularBins
  have hCommon : s.regularBins = s.commonBins := by simpa [hf] using s.regular_freaky_union
  have hdis : Disjoint s.bigBins s.regularBins := by
    rw [hCommon]
    exact (Finset.disjoint_union_left.mp s.hBins_big_common_disjoint).2
  have hVcard : V.card = 12 := by
    have hh := s.classBins_card
    rw [← hCommon,hH,hk] at hh
    dsimp only [V]
    rw [Finset.card_union_of_disjoint hdis]
    omega
  have hCV (i : Fin (n+1)) : C i ∈ V := Finset.mem_union_right _ (s.regularChain_mem hc i)
  have hV (B : Fin (bins I π)) (hB : B ∈ V) : (∃ i, C i = B) ∨ 5/6 ≤ bfLoad I π B := by
    rcases Finset.mem_union.mp hB with hB' | hR
    · exact Or.inr ((s.mem_bigBins B).mp hB').2.2
    · exact Or.inl (s.regularChain_index hc hR)
  by_contra! hn
  exact d3_no_special_opt_of_ranks (s.d2Trace_empty hPairs hc) none V hCV hV hx hhalf hlight
    (Or.inr ⟨hk,hb.ge,by omega,by omega⟩)

set_option maxHeartbeats 1200000 in
/-- Actual last-light joint-charge sum. The cardinality alternative is the
checked residue count and, at OPT 17, `parity_opt17_rank_four_bound`. -/
theorem parity_collision_last_light_bound {n : ℕ} (C : Fin (n+1) ↪ Fin (bins I π))
    (h : D2Trace I π C ∅) {i j : Fin n} (hij : i < j) {a c : Fin I.n}
    (ha : a ∈ receipts I π (C i.succ).val I.n) (hc : c ∈ receipts I π (C j.succ).val I.n)
    (hNoSmall : ∀ k : Fin n, receipts I π (C k.succ).val I.n = d1Medium I π (C k.succ))
    (hCount : 14 ≤ n ∨ (9 ≤ n ∧ (d2Rank4 C ∅ none).card ≤ 4))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/6)
    (hLight : bfLoad I π (C (Fin.last n)) = 2/3 - ε)
    (hJoint : 2 - (6/5)*δ - (3/5)*(if j.succ = Fin.last n then ε else 0) ≤
      d2EdgeCharge C {a,c} s.d0 s.f1 i + d2EdgeCharge C {a,c} s.d0 s.f1 j) :
    (n : ℝ) + 1 - 1/5 - (6/5)*δ ≤ d2RegularWeight C {a,c} s.d0 s.f1 := by
  classical
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  let T := S.filter (fun k => k.succ ≠ Fin.last n)
  let Q := T.filter (fun k => (d1Medium I π (C k.succ)).card = 4)
  let P := T \ Q
  let w (k : Fin n) := d2EdgeCharge C {a,c} s.d0 s.f1 k
  let g (k : Fin n) := w k - 1
  have hBefore (k : Fin (n+1)) (hk : k ≠ Fin.last n) : k < Fin.last n := by
    have he : k.val ≠ n := fun he => hk (Fin.ext he)
    change k.val < n
    have := k.isLt
    omega
  have hPrior (k : Fin (n+1)) (hk : k ≠ Fin.last n) : 2/3 + ε/2 ≤ bfLoad I π (C k) := by
    obtain ⟨u,v,he⟩ := h.ordered_edges k (Fin.last n) (hBefore k hk)
    exact (d1_prior_load_from_light (x := ε/2) he (by linarith only [hLight])).le
  have hLeft (k : Fin n) : k.castSucc ≠ Fin.last n := by
    intro he
    exact k.isLt.ne (congrArg Fin.val he)
  have hDis (k : Fin n) (hk : k ∈ S) : Disjoint (receipts I π (C k.succ).val I.n) ({a,c} : Finset (Fin I.n)) :=
    parity_collision_disjoint_rest C ha hc (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1
  have hBase (k : Fin n) (hk : k ∈ S) : 0 ≤ g k := by
    have hh := s.parity_collision_rest_edge C h ha hc
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
      (show 2/3 ≤ bfLoad I π (C k.castSucc) from by linarith only [hPrior k.castSucc (hLeft k),hε])
    change 1 ≤ w k at hh
    exact sub_nonneg.mpr hh
  have hD1 (k : Fin n) (hk : k ∈ T) :
      (if (d1Medium I π (C k.succ)).card = 4 then (3/20 : ℝ) else 3/10) * ε ≤ g k := by
    obtain ⟨hkS,hkLast⟩ := Finset.mem_filter.mp hk
    obtain ⟨u,v,he⟩ := h.ordered_edges k.castSucc k.succ (by change k.val < k.val + 1; omega)
    have hPaid : Disjoint (d1Medium I π (C k.succ)) ({a,c} : Finset (Fin I.n)) :=
      (hDis k hkS).mono_left (Finset.filter_subset _ _)
    have hh := d1_actual_charge he s.d0 s.f1 (x := ε/2) (by linarith only [hε])
      (by linarith only [hε']) (hPrior k.castSucc (hLeft k)) (hPrior k.succ hkLast) hPaid
    by_cases h4 : (d1Medium I π (C k.succ)).card = 4
    · simp only [h4, if_true]
      have hp := hh.2 h4
      change _ ≤ w k at hp
      change _ ≤ w k - 1
      linarith only [hp]
    · simp only [h4, if_false]
      have h23 : (d1Medium I π (C k.succ)).card = 2 ∨ (d1Medium I π (C k.succ)).card = 3 := by
        rcases d1_rank_cases he with h2 | h3 | h4'
        · exact Or.inl h2
        · exact Or.inr h3
        · exact (h4 h4').elim
      have hp := hh.1 h23
      change _ ≤ w k at hp
      change _ ≤ w k - 1
      linarith only [hp]
  have hQ : Q ⊆ T := Finset.filter_subset _ _
  have hPart : P.card + Q.card = T.card := Finset.card_sdiff_add_card_eq_card hQ
  have hSplit : (∑ k ∈ P, g k) + (∑ k ∈ Q, g k) = ∑ k ∈ T, g k := Finset.sum_sdiff hQ
  have hLoP : (P.card : ℝ) * ((3/10)*ε) ≤ ∑ k ∈ P, g k := by
    have hh := Finset.sum_le_sum (s := P) (f := fun _ => (3/10)*ε) (g := g) (by
      intro k hk
      obtain ⟨hkT,hkQ⟩ := Finset.mem_sdiff.mp hk
      have h4 : (d1Medium I π (C k.succ)).card ≠ 4 := fun h4 => hkQ (Finset.mem_filter.mpr ⟨hkT,h4⟩)
      simpa only [h4,if_false] using hD1 k hkT)
    simpa only [Finset.sum_const,nsmul_eq_mul] using hh
  have hLoQ : (Q.card : ℝ) * ((3/20)*ε) ≤ ∑ k ∈ Q, g k := by
    have hh := Finset.sum_le_sum (s := Q) (f := fun _ => (3/20)*ε) (g := g) (by
      intro k hk
      obtain ⟨hkT,hk4⟩ := Finset.mem_filter.mp hk
      simpa only [hk4,if_true] using hD1 k hkT)
    simpa only [Finset.sum_const,nsmul_eq_mul] using hh
  have hD1sum : ((P.card : ℝ)*(3/10)+(Q.card : ℝ)*(3/20))*ε ≤ ∑ k ∈ T, g k := by
    linarith only [hLoP,hLoQ,hSplit]
  have hN := parity_untouched_earlier_count i j hij
  change n ≤ T.card + 3 ∧ (j.succ = Fin.last n → n = T.card + 2) at hN
  have hCoeff {b : ℝ} (hb : b ≤ (P.card : ℝ)*(3/10)+(Q.card : ℝ)*(3/20)) :
      b*ε ≤ ∑ k ∈ T, g k := (mul_le_mul_of_nonneg_right hb hε).trans hD1sum
  have hGoal : (6/5)*ε + (3/5)*(if j.succ = Fin.last n then ε else 0) ≤ ∑ k ∈ T, g k := by
    by_cases hj : j.succ = Fin.last n
    · simp only [hj, if_true]
      have hn := hN.2 hj
      suffices hp : (9/5)*ε ≤ ∑ k ∈ T, g k by linarith only [hp]
      rcases hCount with hLarge | ⟨hSmall,hFour⟩
      · have hh : (12 : ℝ) ≤ (P.card : ℝ) + Q.card := by
          exact_mod_cast (show 12 ≤ P.card + Q.card by omega)
        exact hCoeff (by linarith only [hh, show (0 : ℝ) ≤ P.card from Nat.cast_nonneg _])
      · have hQ' : Q ⊆ d2Rank4 C ∅ none := by
          intro k hk
          obtain ⟨hkT,hk4⟩ := Finset.mem_filter.mp hk
          have hl := (Finset.mem_filter.mp hkT).2
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,⟨hl,by simp,by simp [d2FreakyGap]⟩,hk4⟩
        have hm : Q.card ≤ 4 := (Finset.card_le_card hQ').trans hFour
        apply parity_last_light_seventeen_budget P.card Q.card ε _ (by omega) hm hε hε' hD1sum
        intro h3
        let e : Fin n ↪ Fin (n+1) := ⟨Fin.succ, fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he))⟩
        have hVol := d3_rank_four_volume h (Q.map e) (by simpa using (show 2 ≤ Q.card by omega))
          (by simpa using (show Q.card ≤ 5 by omega)) (by
            intro k hk
            obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hk
            exact (Finset.mem_filter.mp hl).2)
        simp only [Finset.card_map, Finset.sum_map] at hVol
        change _ < ∑ k ∈ Q, bfLoad I π (C k.succ) at hVol
        have hVolQ := Finset.sum_le_sum (s := Q)
          (f := fun k => (3/10 : ℝ)*(bfLoad I π (C k.succ)-2/3)) (g := g) (by
            intro k hk
            obtain ⟨hkT,hk4⟩ := Finset.mem_filter.mp hk
            obtain ⟨u,v,he⟩ := h.ordered_edges k.castSucc k.succ (by change k.val < k.val + 1; omega)
            have hv := parity_rank4_actual_volume_charge he hk4 (hNoSmall k) s.d0 s.f1 {a,c}
              (hDis k (Finset.mem_filter.mp hkT).1)
            change _ ≤ w k at hv
            change _ ≤ w k - 1
            linarith only [hv])
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hVolQ
        linarith only [hLoP,hSplit,hVol,hVolQ]
    · simp only [hj, if_false, mul_zero, add_zero]
      rcases hCount with hLarge | ⟨hSmall,hFour⟩
      · have hh : (11 : ℝ) ≤ (P.card : ℝ) + Q.card := by
          exact_mod_cast (show 11 ≤ P.card + Q.card by omega)
        exact hCoeff (by linarith only [hh, show (0 : ℝ) ≤ P.card from Nat.cast_nonneg _])
      · have hQ' : Q ⊆ d2Rank4 C ∅ none := by
          intro k hk
          obtain ⟨hkT,hk4⟩ := Finset.mem_filter.mp hk
          have hl := (Finset.mem_filter.mp hkT).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hl,by simp,by simp [d2FreakyGap]⟩,hk4⟩
        have hm : (Q.card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_card hQ').trans hFour
        have hh : (6 : ℝ) ≤ (P.card : ℝ) + Q.card := by
          exact_mod_cast (show 6 ≤ P.card + Q.card by omega)
        exact hCoeff (by linarith only [hm,hh])
  have hSgain := Finset.sum_le_sum_of_subset_of_nonneg (f := g)
    (Finset.filter_subset _ _ : T ⊆ S) (fun k hk _ => hBase k hk)
  rw [show (∑ k ∈ S, g k) = (∑ k ∈ S, w k) - S.card by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]] at hSgain
  have hjS : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.ne.symm]
  have hSCard : (S.card : ℝ) + 2 = n := by
    have ha' := Finset.card_erase_add_one (Finset.mem_univ i)
    have hc' := Finset.card_erase_add_one hjS
    simp only [Finset.card_univ,Fintype.card_fin] at ha'
    change S.card + 1 = _ at hc'
    exact_mod_cast (show S.card + 2 = n by omega)
  have hSum : (∑ k ∈ S, w k) + w j + w i = ∑ k, w k := by
    rw [show S = _ by rfl, Finset.sum_erase_add _ _ hjS, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hFirst : 0 ≤ retainedBonus I π s.d0 s.f1 {a,c} (C 0) :=
    Finset.sum_nonneg fun t _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π t)).le)
  change _ ≤ w i + w j at hJoint
  rw [d2_regular_weight_eq]
  change _ ≤ (6/5) * bfLoad I π (C (Fin.last n)) + (∑ k, w k) + _
  linarith only [hGoal,hSgain,hSCard,hSum,hFirst,hJoint,hLight]

set_option maxHeartbeats 1000000 in
/-- Actual E.3 collision branch with a light terminal bin. The no-small
condition, saturation of H bins and strict residue row bound are explicit
upstream premises; neither the new reserve nor a light edge is assumed paid. -/
theorem parity_cap_of_regular_collision_last_light {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hPairs : s.AdjacentClassPairs) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hρ : opt I + 1 < 2 * (n+1))
    (hResidue : (bins I π : ℝ) = (17/10) * opt I + 1/10)
    (hNoSmall : ∀ l : Fin n, receipts I π (s.regularChain hc l.succ).val I.n =
      d1Medium I π (s.regularChain hc l.succ))
    (hHalf : 1/2 ≤ bfLoad I π (s.regularChain hc (Fin.last n)))
    (hLight : bfLoad I π (s.regularChain hc (Fin.last n)) < 2/3)
    (i j : Fin n) (hij : i < j) (a c : Fin I.n)
    (ha : a ∈ receipts I π (s.regularChain hc i.succ).val I.n)
    (hc' : c ∈ receipts I π (s.regularChain hc j.succ).val I.n)
    (hTwoI : (receipts I π (s.regularChain hc i.succ).val I.n).card = 2)
    (hTwoJ : (receipts I π (s.regularChain hc j.succ).val I.n).card = 2)
    (hRow : s.assignment (π a) = s.assignment (π c))
    (hHeavy : 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a)),
      itemWeight I.size s.d0 s.f1 t) : bins I π ≤ (17 * opt I) / 10 := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let ε := 2/3 - bfLoad I π (C (Fin.last n))
  have hLight' : bfLoad I π (C (Fin.last n)) = 2/3 - ε := by dsimp [ε]; ring
  have hε : 0 ≤ ε := sub_nonneg.mpr hLight.le
  have hε' : ε ≤ 1/6 := by
    have hh : 1/2 ≤ bfLoad I π (C (Fin.last n)) := hHalf
    dsimp [ε]
    linarith only [hh]
  have hx : 0 ≤ ε/2 := by linarith only [hε]
  have hlightX : bfLoad I π (C (Fin.last n)) = 2/3 - 2*(ε/2) := by linarith only [hLight']
  have hTrace := s.d2Trace_empty hPairs hc
  have hCount : 14 ≤ n ∨ (9 ≤ n ∧ (d2Rank4 C ∅ none).card ≤ 4) := by
    by_cases h17 : opt I = 17
    · have h17' : (opt I : ℝ) = 17 := by exact_mod_cast h17
      have hb : (bins I π : ℝ) = 29 := by linarith only [hResidue,h17']
      exact Or.inr ⟨by omega, s.parity_opt17_rank_four_bound hc hPairs hf h17 (by exact_mod_cast hb)
        hH hx hHalf hlightX⟩
    · exact Or.inl (by omega)
  have hAlpha : 8 ≤ d2Alpha C ∅ none := by
    rcases hCount with hn | ⟨hn,h4⟩
    · exact (d2_alpha_count hTrace none (by simp)).2.1 (by omega)
    · by_contra! hlow
      have hEligible : n ≤ (d2Rank23 C ∅ none).card + (d2Rank4 C ∅ none).card + 3 :=
        d2_eligible_count hTrace none (by simp)
      have h5 := d2_low_alpha_many_rank_four C ∅ none (by omega) hlow
      omega
  have hUnreserved := (d2_actual_thresholds hTrace none s.d0 s.f1 hx hHalf hlightX).2 hAlpha
  rw [d2_weight_eq_sub_reserved _ _ _ _ (by simp), Finset.sum_empty, sub_zero] at hUnreserved
  have hBase : (n : ℝ) + 1 - 1/5 ≤ ∑ B ∈ s.regularBins, bfWeight I π s.d0 s.f1 B := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
    simpa only [Function.comp_apply] using hUnreserved
  obtain ⟨z,hz,_,hhi,hJoint⟩ := s.parity_regular_collision_replacement hc hPairs hH
    (fun _ hz => s.parity_delta_lt_sixth hc hf hH hk hResidue hBase hz)
    i j hij a c ha hc' hTwoI hTwoJ hRow hHeavy
  have hPrior (l : Fin (n+1)) (hl : l ≠ Fin.last n) : 2/3 ≤ bfLoad I π (C l) := by
    have hlt : l < Fin.last n := by
      have hne : l.val ≠ n := fun he => hl (Fin.ext he)
      change l.val < n
      have := l.isLt
      omega
    obtain ⟨u,v,he⟩ := hTrace.ordered_edges l (Fin.last n) hlt
    have hh := d1_prior_load_from_light he hlightX
    change 2/3 + ε/2 < bfLoad I π (C l) at hh
    linarith only [hh,hε]
  let u : ℝ := if j.succ = Fin.last n then ε else 0
  have hu : 0 ≤ u := by dsimp [u]; split_ifs <;> first | exact hε | exact le_rfl
  have hu' : 2/3 - u ≤ bfLoad I π (C j.succ) := by
    by_cases he : j.succ = Fin.last n
    · simp only [u, he, if_true, hLight', le_refl]
    · simpa only [u, he, if_false, sub_zero] using hPrior j.succ he
  have hv' : 2/3 - 0 ≤ bfLoad I π (C j.castSucc) := by
    rw [sub_zero]
    exact hPrior j.castSucc (fun he => j.isLt.ne (congrArg Fin.val he))
  have hCharge := hJoint u 0 hu le_rfl hu' hv'
  simp only [mul_zero, sub_zero] at hCharge
  apply s.parity_finish_regular_collision hc hf hH hk hz {a,c} ?_ ?_ hhi
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨i.succ, Fin.ext (mem_receipts.mp ha).2.symm⟩
    · exact ⟨j.succ, Fin.ext (mem_receipts.mp hc').2.symm⟩
  · exact s.parity_collision_last_light_bound C hTrace hij ha hc' hNoSmall hCount hε hε' hLight' hCharge

set_option maxHeartbeats 1000000 in
/-- Actual E.3 collision branch with a light nonterminal bin. The existing
Case 2 subset charge applies to the untouched actual edges; the terminal
surplus covers either local light loss in the joint charge. -/
theorem parity_cap_of_regular_collision_middle_light {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hPairs : s.AdjacentClassPairs) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I)
    (hResidue : (bins I π : ℝ) = (17/10) * opt I + 1/10)
    (l : Fin n) (hLight : bfLoad I π (s.regularChain hc l.castSucc) < 2/3)
    (i j : Fin n) (hij : i < j) (a c : Fin I.n)
    (ha : a ∈ receipts I π (s.regularChain hc i.succ).val I.n)
    (hc' : c ∈ receipts I π (s.regularChain hc j.succ).val I.n)
    (hTwoI : (receipts I π (s.regularChain hc i.succ).val I.n).card = 2)
    (hTwoJ : (receipts I π (s.regularChain hc j.succ).val I.n).card = 2)
    (hRow : s.assignment (π a) = s.assignment (π c))
    (hHeavy : 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a)),
      itemWeight I.size s.d0 s.f1 t) : bins I π ≤ (17 * opt I) / 10 := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let ε := 2/3 - bfLoad I π (C l.castSucc)
  have hLight' : bfLoad I π (C l.castSucc) = 2/3 - ε := by dsimp [ε]; ring
  have hε : 0 < ε := sub_pos.mpr hLight
  have hTrace := s.d2Trace_empty hPairs hc
  have hUnreserved := case2_regular_weight hTrace l s.d0 s.f1 hε hLight'
  rw [d2_weight_eq_sub_reserved _ _ _ _ (by simp), Finset.sum_empty, sub_zero] at hUnreserved
  have hBase : (n : ℝ) + 1 - 1/5 ≤ ∑ B ∈ s.regularBins, bfWeight I π s.d0 s.f1 B := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
    change _ ≤ ∑ k : Fin (n+1), bfWeight I π s.d0 s.f1 (C k)
    linarith only [hUnreserved,hε]
  obtain ⟨z,hz,_,hhi,hJoint⟩ := s.parity_regular_collision_replacement hc hPairs hH
    (fun _ hz => s.parity_delta_lt_sixth hc hf hH hk hResidue hBase hz)
    i j hij a c ha hc' hTwoI hTwoJ hRow hHeavy
  let u : ℝ := if j.succ = l.castSucc then ε else 0
  let v : ℝ := if j.castSucc = l.castSucc then ε else 0
  have hDef (k : Fin (n+1)) : 2/3 - (if k = l.castSucc then ε else 0) ≤ bfLoad I π (C k) := by
    split_ifs with hEq
    · rw [hEq,hLight']
    · rw [sub_zero]
      rcases lt_or_gt_of_ne hEq with ht | ht
      · obtain ⟨p,q,he⟩ := hTrace.ordered_edges k l.castSucc ht
        have hh := d1_prior_load_from_light (x := ε/2) he (by linarith only [hLight'])
        change 2/3 + ε/2 < bfLoad I π (C k) at hh
        linarith only [hh,hε]
      · have hh := (case2_later_geometry hTrace l ht hε hLight').1
        linarith only [hh,hε]
  have hU : 0 ≤ u := by dsimp [u]; split_ifs <;> first | exact hε.le | exact le_rfl
  have hV : 0 ≤ v := by dsimp [v]; split_ifs <;> first | exact hε.le | exact le_rfl
  have hAllowance : (3/5)*u + (6/5)*v ≤ (6/5)*ε := by
    dsimp [u,v]
    split_ifs with hu hv hv
    · have he : j.succ = j.castSucc := hu.trans hv.symm
      have he' := congrArg Fin.val he
      change j.val+1 = j.val at he'
      omega
    all_goals linarith only [hε]
  have hCharge := hJoint u v hU hV (hDef j.succ) (hDef j.castSucc)
  let T : Finset (Fin n) := (Finset.univ.erase i).erase j
  let w (k : Fin n) := d2EdgeCharge C {a,c} s.d0 s.f1 k
  have hEmpty (k : Fin n) (hk : k ∈ T) : d2EdgeCharge C ∅ s.d0 s.f1 k = w k := by
    have hd := parity_collision_disjoint_rest C ha hc' (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1
    have he : receipts I π (C k.succ).val I.n \ ({a,c} : Finset (Fin I.n)) = receipts I π (C k.succ).val I.n := by
      ext t
      exact ⟨fun ht => (Finset.mem_sdiff.mp ht).1,
        fun ht => Finset.mem_sdiff.mpr ⟨ht,Finset.disjoint_left.mp hd ht⟩⟩
    change _ = d2EdgeCharge C {a,c} s.d0 s.f1 k
    simp [d2EdgeCharge, retainedBonus, he]
  have hRest := case2_subsum hTrace l s.d0 s.f1 hε hLight' T
  have hRestEq := Finset.sum_congr (s₁ := T) rfl hEmpty
  rw [hRestEq] at hRest
  have hjT : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.ne.symm]
  have hTCard : (T.card : ℝ) + 2 = n := by
    have ha' := Finset.card_erase_add_one (Finset.mem_univ i)
    have hc' := Finset.card_erase_add_one hjT
    simp only [Finset.card_univ,Fintype.card_fin] at ha'
    change T.card + 1 = _ at hc'
    exact_mod_cast (show T.card + 2 = n by omega)
  have hSum : (∑ k ∈ T, w k) + w j + w i = ∑ k, w k := by
    rw [show T = _ by rfl, Finset.sum_erase_add _ _ hjT, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hFirst : 0 ≤ retainedBonus I π s.d0 s.f1 {a,c} (C 0) :=
    Finset.sum_nonneg fun t _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π t)).le)
  apply s.parity_finish_regular_collision hc hf hH hk hz {a,c} ?_ ?_ hhi
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨i.succ, Fin.ext (mem_receipts.mp ha).2.symm⟩
    · exact ⟨j.succ, Fin.ext (mem_receipts.mp hc').2.symm⟩
  · rw [d2_regular_weight_eq]
    change _ ≤ (6/5) * bfLoad I π (C (Fin.last n)) + (∑ k, w k) + _
    change _ ≤ w i + w j at hCharge
    change _ < (6/5) * bfLoad I π (C (Fin.last n)) + ∑ k ∈ T, w k at hRest
    linarith only [hTCard,hSum,hRest,hCharge,hAllowance,hFirst]

/-- All three load cases of the regular E.3 collision repair, on the actual
selected packing and regular chain. The remaining E.3 integration is to
supply the upstream residue structure and handle the no-collision branch. -/
theorem parity_cap_of_regular_collision {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hPairs : s.AdjacentClassPairs) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hρ : opt I + 1 < 2 * (n+1))
    (hResidue : (bins I π : ℝ) = (17/10) * opt I + 1/10)
    (hNoSmall : ∀ l : Fin n, receipts I π (s.regularChain hc l.succ).val I.n =
      d1Medium I π (s.regularChain hc l.succ))
    (hHalf : 1/2 ≤ bfLoad I π (s.regularChain hc (Fin.last n)))
    (i j : Fin n) (hij : i < j) (a c : Fin I.n)
    (ha : a ∈ receipts I π (s.regularChain hc i.succ).val I.n)
    (hc' : c ∈ receipts I π (s.regularChain hc j.succ).val I.n)
    (hTwoI : (receipts I π (s.regularChain hc i.succ).val I.n).card = 2)
    (hTwoJ : (receipts I π (s.regularChain hc j.succ).val I.n).card = 2)
    (hRow : s.assignment (π a) = s.assignment (π c))
    (hHeavy : 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a)),
      itemWeight I.size s.d0 s.f1 t) : bins I π ≤ (17 * opt I) / 10 := by
  by_cases hAll : ∀ l : Fin (n+1), 2/3 ≤ bfLoad I π (s.regularChain hc l)
  · exact s.parity_cap_of_regular_collision_all_heavy hc hPairs hf hH hk hResidue hAll
      i j hij a c ha hc' hTwoI hTwoJ hRow hHeavy
  · push_neg at hAll
    obtain ⟨l,hl⟩ := hAll
    by_cases hLast : l = Fin.last n
    · rw [hLast] at hl
      exact s.parity_cap_of_regular_collision_last_light hc hPairs hf hH hk hmod hρ hResidue
        hNoSmall hHalf hl i j hij a c ha hc' hTwoI hTwoJ hRow hHeavy
    · have hlt : l.val < n := by
        have hn : l.val ≠ n := fun he => hLast (Fin.ext he)
        have := l.isLt
        omega
      let L : Fin n := ⟨l.val,hlt⟩
      have hEq : L.castSucc = l := Fin.ext rfl
      rw [← hEq] at hl
      exact s.parity_cap_of_regular_collision_middle_light hc hPairs hf hH hk hResidue
        L hl i j hij a c ha hc' hTwoI hTwoJ hRow hHeavy

/-- The exact E.3 parity conclusion for the actual later 2-bins: either the
joint-charge repair closes the violated branch, or an offline row avoids
all of those 2-items. In the latter case exceptional eligibility is the
separate opening-triple step of E.1. -/
theorem parity_regular_cap_or_unhit_row {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hNorm : s.NormalizedClassTrace) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I) (hmod : opt I % 10 = 7)
    (hρ : opt I + 1 < 2 * (n+1))
    (hResidue : (bins I π : ℝ) = (17/10) * opt I + 1/10)
    (hNoSmall : ∀ l : Fin n, receipts I π (s.regularChain hc l.succ).val I.n =
      d1Medium I π (s.regularChain hc l.succ))
    (hHalf : 1/2 ≤ bfLoad I π (s.regularChain hc (Fin.last n)))
    (hHeavy : ∀ r : Fin (opt I), 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = r),
      itemWeight I.size s.d0 s.f1 t) :
    bins I π ≤ (17 * opt I) / 10 ∨
      ∃ r : Fin (opt I), ∀ i : Fin n,
        (receipts I π (s.regularChain hc i.succ).val I.n).card = 2 →
          ∀ a ∈ receipts I π (s.regularChain hc i.succ).val I.n, s.assignment (π a) ≠ r := by
  classical
  by_cases hCap : bins I π ≤ (17*opt I)/10
  · exact Or.inl hCap
  apply Or.inr
  let R (i : Fin n) := receipts I π (s.regularChain hc i.succ).val I.n
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (R i).card = 2)
  let U := S.biUnion R
  let f (a : Fin I.n) := s.assignment (π a)
  have hInj : Set.InjOn f U := by
    intro a ha b hb he
    obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp hb
    have hi2 := (Finset.mem_filter.mp hi).2
    have hj2 := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hCap (s.parity_cap_of_regular_collision hc hNorm.classPairs hf hH hk hmod hρ hResidue
        hNoSmall hHalf i j hlt a b ha hb hi2 hj2 he (hHeavy (f a)))).elim
    · exact s.parity_same_two_injective hNorm hi2 ha hb he
    · exact (hCap (s.parity_cap_of_regular_collision hc hNorm.classPairs hf hH hk hmod hρ hResidue
        hNoSmall hHalf j i hgt b a hb ha hj2 hi2 he.symm (hHeavy (f b)))).elim
  have hCard : U.card = 2 * S.card := by
    unfold U
    rw [Finset.card_biUnion]
    · calc
        (∑ i ∈ S, (R i).card) = ∑ _i ∈ S, (2 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = _ := by simp [mul_comm]
    · intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have he : s.regularChain hc i.succ = s.regularChain hc j.succ :=
        Fin.ext ((mem_receipts.mp ha).2.trans (mem_receipts.mp hb).2.symm)
      exact hne (Fin.ext (Nat.succ.inj (congrArg Fin.val ((s.regularChain hc).injective he))))
  have hMissing : ∃ r : Fin (opt I), r ∉ U.image f := by
    by_contra! h
    have he : U.image f = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) (fun r _ => h r)
    have he' := congrArg Finset.card he
    rw [Finset.card_image_of_injOn hInj,hCard,Finset.card_univ,Fintype.card_fin] at he'
    omega
  obtain ⟨r,hr⟩ := hMissing
  refine ⟨r,?_⟩
  intro i hi a ha hrow
  exact hr (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,ha⟩, hrow⟩)

end ClassSelection
end BFAbsolute.DosaSgall
