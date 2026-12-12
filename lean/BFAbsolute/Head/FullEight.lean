import BFAbsolute.Head.ShortCutProjection
import BFAbsolute.Head.FullBill
import BFAbsolute.Head.Nonfull
import BFAbsolute.Head.MajorizationLMNumeric
import BFAbsolute.Head.NumericsFullE8Rate
import BFAbsolute.Splice.Global

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut
open scoped BigOperators

theorem oldCount_zero_implies_cut_zero (I : Instance) (π : Order I) (q : ℝ)
    (h : oldCount I π q = 0) : cutTime I π q = 0 := by
  by_contra hne
  obtain ⟨j, hj, _, _⟩ := cutTime_nonempty I π q hne
  have hd := destAt_lt I π j
  rw [hj] at hd
  change destAt I π j < oldCount I π q at hd
  omega

private noncomputable def shortScore (k : ℕ) (w : List ℕ) : ℝ := by
  classical
  exact if ShortWaitEvent k w then 1 else 0

private theorem e8_real_count :
    (𝔼 σ : Equiv.Perm (Fin 16), shortScore 8 (List.ofFn fun i => (σ i).val)) = 7472053 / 129729600 := by
  classical
  have he := congrArg (fun q : ℚ => (q : ℝ)) NumericsFull.Eight.e8Event_eight
  change (↑(𝔼 σ : Equiv.Perm (Fin 16), NumericsFull.Eight.e8Indicator 8 (NumericsFull.labelledWord σ)) : ℝ) = _ at he
  rw [Fintype.expect_eq_sum_div_card] at he ⊢
  push_cast at he
  have hpoint (σ : Equiv.Perm (Fin 16)) :
      (↑(NumericsFull.Eight.e8Indicator 8 (NumericsFull.labelledWord σ)) : ℝ) =
        shortScore 8 (List.ofFn fun i => (σ i).val) := by
    unfold NumericsFull.Eight.e8Indicator NumericsFull.Eight.E8 shortScore ShortWaitEvent NumericsFull.labelledWord
    split <;> simp_all
  simp_rw [hpoint] at he
  simpa using he

/-- The full third-price eight-bin branch. Only the independently supplied
Dósa--Sgall top cap is left as a premise. -/
theorem full_eight_ratio (hdet : BFAbsolute.External.DosaSgall) (I : Instance)
    (hk : opt I = 8) (hprice : totalPrice I (1 / 3) = 12) : ratio I ≤ (34 / 21 : ℝ) := by
  classical
  have hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ) := by rw [hk, hprice]; norm_num
  obtain ⟨A⟩ := exists_full_third_matching I hfull
  let E (π : Order I) := ShortWaitEvent (opt I) ((project I (thirdStock I) π).map A.code)
  have hcap (π : Order I) : bins I π ≤ 13 := by simpa [hk] using hdet I π
  refine full_eight_of_event I hk hcap E ?_ ?_ ?_
  · intro π hB
    by_cases hhi : (9 / 26 : ℝ) ≤ maxPrefix I π (1 / 3) (18 / 13)
    · exact Or.inl hhi
    by_cases hmany : 2 ≤ oldCount I π (1 / 3)
    · exact False.elim (hhi (full_third_eight_long_peak I π hprice hk hB hmany).le)
    have hold : oldCount I π (1 / 3) = 1 := by
      by_contra hn
      have hzero := oldCount_zero_implies_cut_zero I π (1 / 3) (by omega)
      have hb := empty_cut_bound I π (1 / 3) hzero
      rw [hprice, hB] at hb
      norm_num at hb
    have ht : (bins I π : ℝ) = totalPrice I (1 / 3) + 1 := by rw [hB, hprice]; norm_num
    exact Or.inr (third_short_projected_event I π A hfull ht hold (18 / 13) (by norm_num)
      ((le_of_not_ge hhi).trans (by norm_num)))
  · have hm := full_eight_peak_mean_le I hk hfull
    norm_num at hm ⊢
    exact hm
  · change permMean I (fun π => shortScore (opt I) ((project I (thirdStock I) π).map A.code)) ≤ _
    rw [A.coded_expect (shortScore (opt I))]
    rw [hk]
    exact e8_real_count.le

/-- Actual eight-bin layer; only the frozen deterministic cap is external. -/
theorem eight (hdet : BFAbsolute.External.DosaSgall) (I : Instance) (hk : opt I = 8) :
    ratio I ≤ (34 / 21 : ℝ) := by
  rcases (totalPrice_le I (1 / 3) (by norm_num)).lt_or_eq with h | h
  · exact nonfull_six_eight hdet I (Or.inr hk) h
  · rw [hk] at h
    exact full_eight_ratio hdet I hk (by norm_num at h ⊢; exact h)

end BFAbsolute.Head
