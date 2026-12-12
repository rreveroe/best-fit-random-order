import BFAsymptotic.ThresholdHighBucket

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Keys are computed only from head loads and the fixed complete-stock
CDF. The bottom and top of a chosen bucket are likewise head data. -/
def cdfBucketKey (s : State) (F : ℝ → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (i : Fin s.length) : Fin (1+⌊1/δ⌋₊) :=
  ⟨⌊F (1-s.get i)/δ⌋₊,by
    have hh := Nat.floor_mono (div_le_div_of_nonneg_right (hF (1-s.get i)).2 hd.le)
    omega⟩

theorem cdf_same_bucket (s : State) (F : ℝ → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {i j : Fin s.length}
    (he : cdfBucketKey s F δ hd hF i = cdfBucketKey s F δ hd hF j) :
    F (1-s.get j)-F (1-s.get i) ≤ δ := by
  have h : ⌊F (1-s.get i)/δ⌋₊ = ⌊F (1-s.get j)/δ⌋₊ := congrArg Fin.val he
  have h₁ := Nat.floor_le (div_nonneg (hF (1-s.get i)).1 hd.le)
  have h₂ := Nat.lt_floor_add_one (F (1-s.get j)/δ)
  rw [← h] at h₂
  have hn : F (1-s.get j)/δ - F (1-s.get i)/δ ≤ 1 := by linarith only [h₁,h₂]
  rw [← sub_div,div_le_iff₀ hd,one_mul] at hn
  exact hn

/-- A head-selected CDF bucket has a surviving old address, with a
fixed band obtained by taking the extreme head rooms in that bucket.
The survivor is used below the quantifier over words, never in the key. -/
theorem high_head_bucket_band (s : State) (t : ℝ) (ht : 0 < t) (F : ℝ → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (Q : ℕ)
    (hhigh : (1+⌊1/δ⌋₊)*Q < ((Finset.univ : Finset (Fin s.length)).filter (fun i => t ≤ 1-s.get i)).card) :
    ∃ u w : ℝ, t ≤ u ∧ u ≤ w ∧ F w-F u ≤ δ ∧
      ∀ (xs : List ℝ), (∀ x ∈ xs, 0 < x) →
        ((xs.filter (fun x => decide (t < x))).length:ℝ)+1+2*fillerVolume t xs/t ≤ Q →
        ∃ i : Fin s.length, u ≤ 1-s.get i ∧ 1-s.get i ≤ w ∧
          ∀ a : Fin xs.length, blockDest s xs a ≠ i.val := by
  let key := cdfBucketKey s F δ hd hF
  obtain ⟨j,hj⟩ := select_head_bucket s t key Q hhigh
  let B := headBucket s t key j
  let R := B.image (fun i => 1-s.get i)
  have hB : B.Nonempty := Finset.card_pos.mp ((Nat.zero_le Q).trans_lt hj)
  have hR : R.Nonempty := hB.image _
  let u := R.min' hR
  let w := R.max' hR
  obtain ⟨i,hi,hu⟩ := Finset.mem_image.mp (R.min'_mem hR)
  obtain ⟨k,hk,hw⟩ := Finset.mem_image.mp (R.max'_mem hR)
  refine ⟨u,w,?_,R.min'_le w (R.max'_mem hR),?_,?_⟩
  · change t ≤ R.min' hR
    rw [← hu]; exact (Finset.mem_filter.mp hi).2.1
  · change F (R.max' hR) - F (R.min' hR) ≤ δ
    rw [← hu,← hw]
    exact cdf_same_bucket s F δ hd hF (((Finset.mem_filter.mp hi).2.2).trans ((Finset.mem_filter.mp hk).2.2).symm)
  · intro xs hxs hQ
    have hh : (Q:ℝ) < B.card := by exact_mod_cast hj
    obtain ⟨a,ha,hA⟩ := high_bucket_survives s xs t ht hxs key j (hQ.trans_lt hh)
    have hmem : 1-s.get a ∈ R := Finset.mem_image_of_mem _ ha
    exact ⟨a,R.min'_le _ hmem,R.le_max' _ hmem,hA⟩

end
end BFAsymptotic
