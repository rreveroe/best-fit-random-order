import BFAbsolute.Head.ThirdReduction
import BFAbsolute.Head.PivotProbability
import BFAbsolute.Splice.Global

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

private theorem prefixBound_iff_wordPeak {α : Type*} {n : ℕ} (x : α → ℝ) (w : Fin n → α) (d : ℝ) :
    Pivot.PrefixBound x d (List.ofFn w) ↔ peak (wordStep (fun j => x (w j))) n ≤ d := by
  have ht (t : ℕ) (h : t ≤ n) : (List.ofFn w).take t = List.ofFn (fun j : Fin t => w (j.castLE h)) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left h]
    · intro i hi hj
      simp
  have hs (t : ℕ) (h : t ≤ n) : Pivot.stepSum x ((List.ofFn w).take t) =
      height (wordStep (fun j => x (w j))) t := by
    rw [ht t h, Pivot.stepSum, List.map_ofFn, List.sum_ofFn, height_wordStep_eq_sum_cast _ h]
    rfl
  constructor
  · intro hf
    apply Finset.sup'_le _ _ _
    intro t hmem
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
    rw [← hs t h]
    exact hf t (by simpa using h)
  · intro hp t ht'
    have ht'' : t ≤ n := by simpa using ht'
    rw [hs t ht'']
    exact (height_le_peak _ ht'').trans hp

/-- Transfer the circle pivot probability to the exact `wordStep` peak, and
combine the strictly negative and empty-negative-label cases. -/
theorem good_peak_of_neg_count (I : Instance) (x : Label I → ℝ)
    (hs : ∑ i, x i ≤ 0) (hdrop : ∀ i, -(1 / 4 : ℝ) < x i)
    (hc : (Finset.univ.filter fun i => x i < 0).card ≤ opt I) :
    (2 : ℝ) / ((opt I : ℝ) + 1) ≤ permMean I (fun π =>
      if peak (wordStep (fun j => x (π j))) I.n ≤ 1 / 4 then 1 else 0) := by
  classical
  let neg : Label I → Bool := fun i => decide (x i < 0)
  let labels := List.finRange I.n
  let F := (labels.filter neg).length
  let e : Fin labels.length ≃ Label I := finCongr (List.length_finRange (n := I.n))
  let W : Equiv.Perm (Fin labels.length) ≃ Order I := e.permCongr
  have hn : ∀ a, neg a = false → 0 ≤ x a := by
    intro a h
    exact le_of_not_gt (of_decide_eq_false h)
  have hlist : Pivot.stepSum x labels ≤ 0 := by
    simp only [Pivot.stepSum, labels, List.finRange, List.map_ofFn, List.sum_ofFn]
    exact hs
  have hF : F ≤ opt I := by
    have hnop := (List.nodup_finRange I.n).filter neg
    have hset : (labels.filter neg).toFinset = Finset.univ.filter (fun i => x i < 0) := by
      ext i
      simp [neg, labels]
    change (labels.filter neg).length ≤ opt I
    rw [← List.toFinset_card_of_nodup hnop, hset]
    exact hc
  let score (π : Order I) : ℝ := if peak (wordStep (fun j => x (π j))) I.n ≤ 1 / 4 then 1 else 0
  have hword (σ : Equiv.Perm (Fin labels.length)) :
      (List.ofFn (fun i => labels.get (σ i))) = List.ofFn (fun i => W σ i) := by
    have he (j : Fin labels.length) : labels.get j = e j := by
      rw [show labels.get j = (List.finRange I.n).get ⟨j.val, j.isLt⟩ by rfl, List.get_finRange]
      exact Fin.ext rfl
    simp_rw [he]
    apply List.ext_getElem
    · simp [labels]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      change e (σ _) = e (σ _)
      congr 2
  have hscore (σ : Equiv.Perm (Fin labels.length)) : Pivot.prefixGoodScore x (1 / 4) labels σ = score (W σ) := by
    unfold Pivot.prefixGoodScore score
    rw [hword σ]
    simp only [prefixBound_iff_wordPeak]
  have hmean : (∑ σ, Pivot.prefixGoodScore x (1 / 4) labels σ) / Fintype.card (Equiv.Perm (Fin labels.length)) =
      permMean I score := by
    unfold permMean
    rw [Fintype.card_congr W]
    simp_rw [hscore]
    rw [Equiv.sum_comp W score]
  change _ ≤ permMean I score
  by_cases hz : F = 0
  · have hempty : labels.filter neg = [] := List.length_eq_zero_iff.mp hz
    have hconst (π : Order I) : score π = 1 := by
      let σ := W.symm π
      have hzero := Pivot.prefixBound_shuffle_of_no_negative x neg labels hn hempty hlist σ
      rw [hword σ, W.apply_symm_apply] at hzero
      have hpeak := (prefixBound_iff_wordPeak x (fun j => π j) 0).mp hzero
      exact if_pos (hpeak.trans (by norm_num))
    rw [show score = fun _ => 1 from funext hconst, permMean_const]
    have hk : (1 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hk]
  · have hp := Pivot.pivot_good x neg labels (1 / 4) (List.nodup_finRange I.n) (by norm_num) hn
      (Nat.pos_of_ne_zero hz) (fun a _ => by linarith only [hdrop a]) hlist
    rw [hmean] at hp
    refine le_trans ?_ hp
    have hF' : (F : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hF
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hF'])

/-- Non-full third-price branch: the original uniform labelled BF run receives
its integer top-layer saving, given only the independently supplied pointwise cap. -/
theorem nonfull_top (I : Instance) (C : ℕ)
    (hC : (C : ℝ) = (3 / 2 : ℝ) * (opt I : ℝ) + 1) (hcap : ∀ π, bins I π ≤ C)
    (hP : totalPrice I (1 / 3) < (3 / 2 : ℝ) * (opt I : ℝ)) :
    expectedBins I ≤ (C : ℝ) - 2 / ((opt I : ℝ) + 1) := by
  obtain ⟨d, hd, hpay, hs, hneg, hc⟩ := third_reduction I
  have h := third_nonfull_of_good_peak I C hC hcap d hd hP hpay
  exact h.trans (sub_le_sub_left (good_peak_of_neg_count I (fun i => thirdRaw I i - d i) hs hneg hc) _)

/-- Both non-full-price branches are available from the exact cap interface.
This still makes no claim about a full third-price run or the cap theorem. -/
theorem nonfull_six_eight (hdet : BFAbsolute.External.DosaSgall) (I : Instance)
    (hk : opt I = 6 ∨ opt I = 8)
    (hp : totalPrice I (1 / 3) < (3 / 2 : ℝ) * (opt I : ℝ)) :
    ratio I ≤ (34 / 21 : ℝ) := by
  have hopt : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
  apply (div_le_iff₀ hopt).2
  rcases hk with h | h
  · have he : (10 : ℝ) = 3 / 2 * (opt I : ℝ) + 1 := by rw [h]; norm_num
    have hm := nonfull_top I 10 he (fun π => by simpa [h] using hdet I π) hp
    rw [h] at hm ⊢
    norm_num at hm ⊢
    linarith only [hm]
  · have he : (13 : ℝ) = 3 / 2 * (opt I : ℝ) + 1 := by rw [h]; norm_num
    have hm := nonfull_top I 13 he (fun π => by simpa [h] using hdet I π) hp
    rw [h] at hm ⊢
    norm_num at hm ⊢
    linarith only [hm]

end BFAbsolute.Head
