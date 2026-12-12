import BFAsymptotic.WarmBlockMaskFibers

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*} {m u h : ℕ} {P : CausalPolicy A m u}

abbrev SampleSmall {B : Type*} (size : A → ℝ) (label : B → A) := {b : B // size (label b) ≤ 1/2}

def residualBlockKappa {B : Type*} [Fintype B] (size : A → ℝ) (label : B → A) (reserved : Finset A) : ℝ :=
  ssKappa (fun b : SampleSmall size label => size (label b.val)) (fun b => label b.val ∈ reserved)

theorem residualBlockKappa_bounds {B : Type*} [Fintype B] (size : A → ℝ) (label : B → A) (reserved : Finset A) :
    0 ≤ residualBlockKappa size label reserved ∧ residualBlockKappa size label reserved ≤ 1 := by
  unfold residualBlockKappa ssKappa
  refine ⟨le_min (by norm_num) (le_ciInf (fun z => ?_)),min_le_left _ _⟩
  unfold ssProfile
  exact add_nonneg (fraction_bounds _).1 (mul_nonneg (by norm_num) (fraction_bounds _).1)

private theorem mean_sub_scale {X : Type*} [Fintype X] (κ : ℝ) (a b : X → ℝ) :
    mean (fun x => κ*a x-b x) = κ*mean a-mean b := by
  unfold mean
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc]

namespace BlockWindow
variable (D : BlockWindow P h)

private theorem no_small_count {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (hw : ¬ Nonempty (SampleSmall size label)) (w : Fin h → B) :
    D.countWord initial size base label w = 0 := by
  let I := D.runWord initial size base label w
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht,⟨p⟩⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨i,hi,hl⟩ := P.regular_only initial size (fillWord D.site base (label ∘ w)) t p.secondLabel p.smallSecond.1
  have hs : D.start ≤ t.val := p.inBlock.trans p.ordered.le
  obtain ⟨j,rfl⟩ := (D.sites i).mp (by rw [hi]; exact ⟨hs,ht⟩)
  have hx := p.smallSecond.2
  change size p.secondLabel ≤ 1/2 at hx
  rw [← hl,fillWord_at] at hx
  exact hw ⟨⟨w j,hx⟩⟩

private theorem split_clock_word {B : Type*} {s : ℕ} (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (rep : Fin h → B) (pos : Fin s ↪ Fin h) (w : Fin s → SampleSmall size label) :
    fillWord D.site base (label ∘ fillWord pos rep (fun j => (w j).val)) =
      patch size (pos.trans D.site) (fillWord D.site base (label ∘ rep))
        (fun j => ⟨label (w j).val,(w j).property⟩) := by
  funext i
  by_cases hi : ∃ k, D.site k = i
  · obtain ⟨k,rfl⟩ := hi
    rw [fillWord_at]
    by_cases hk : ∃ j, pos j = k
    · obtain ⟨j,rfl⟩ := hk
      rw [show D.site (pos j) = (pos.trans D.site) j from rfl,patch_at]
      change label (fillWord pos rep (fun j => (w j).val) (pos j)) = _
      rw [fillWord_at]
    · have hn : ¬ ∃ j, (pos.trans D.site) j = D.site k := fun ⟨j,hj⟩ => hk ⟨j,D.site.injective hj⟩
      rw [patch,dif_neg hn,fillWord_at]
      change label (fillWord pos rep (fun j => (w j).val) k) = label (rep k)
      rw [fillWord_else _ _ _ _ hk]
  · have hn : ¬ ∃ j, (pos.trans D.site) j = i := fun ⟨j,hj⟩ => hi ⟨pos j,hj⟩
    rw [fillWord_else _ _ _ _ hi,patch,dif_neg hn,fillWord_else _ _ _ _ hi]

set_option maxHeartbeats 900000 in
/-- IID part of U1-FULL-BLOCK. This is unconditional over the small mask
and over the large labels, with only the earlier history fixed. -/
theorem iid_full_block [Fintype A] {B : Type*} [Fintype B] [Nonempty B] (initial : State) (size : A → ℝ)
    (base : Fin m → A) (label : B → A) (reserved : Finset A) (g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let c (w : Fin h → B) : ℝ := D.countWord initial size base label w
    let Z (w : Fin h → B) : ℝ := D.scoreWord initial size base label reserved w
    residualBlockKappa size label reserved * mean c ≤ mean Z + 2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ) := by
  let c (w : Fin h → B) : ℝ := D.countWord initial size base label w
  let Z (w : Fin h → B) : ℝ := D.scoreWord initial size base label reserved w
  let κ := residualBlockKappa size label reserved
  let d := 2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  change κ*mean c ≤ mean Z+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)
  rw [add_assoc]
  change κ*mean c ≤ mean Z+d
  by_cases he : Nonempty (SampleSmall size label)
  · letI : Nonempty (SampleSmall size label) := he
    let small (x : B) := size (label x) ≤ 1/2
    let key := blockMaskKey (h := h) small
    suffices hh : mean (fun w => κ*c w-Z w) ≤ d by
      have hx := mean_sub_scale κ c Z
      linarith only [hh,hx]
    apply mean_le_of_fiber_mean_le key
    intro k hk
    obtain ⟨rep,hrep⟩ := Classical.choice hk
    subst k
    let S := smallSites small rep
    let φ := representativeMaskFiber small rep
    let loc := (smallSitesEmb small rep).toEmbedding
    let pos := loc.trans D.site
    let fixed := fillWord D.site base (label ∘ rep)
    let stock : SampleSmall size label → Small size := fun a => ⟨label a.val,a.property⟩
    have hmo : StrictMono pos := D.ordered.comp (smallSitesEmb small rep).strictMono
    have hins (j : Fin S.card) : D.start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < D.stop :=
      (D.sites _).mpr ⟨loc j,rfl⟩
    have hmask (i : Fin m) (h₁ : D.start ≤ (P.calendar (.inl i)).val) (h₂ : (P.calendar (.inl i)).val < D.stop)
        (hs : size (fixed i) ≤ 1/2) : ∃ j, pos j = i := by
      obtain ⟨l,rfl⟩ := (D.sites i).mp ⟨h₁,h₂⟩
      change size (fillWord D.site base (label ∘ rep) (D.site l)) ≤ 1/2 at hs
      rw [fillWord_at] at hs
      obtain ⟨q,hq⟩ := (mem_smallSitesEmb small rep l).mp hs
      exact ⟨q,congrArg D.site hq⟩
    have hs := P.masked_residual_virtual_score_mean initial size hI hA D.start D.stop pos hmo fixed stock hmask hins reserved hg
    dsimp only at hs
    simp_rw [mean_word_eq_iid] at hs
    let cc (w : Fin S.card → SampleSmall size label) := c (φ.symm w).val
    let zz (w : Fin S.card → SampleSmall size label) := Z (φ.symm w).val
    have hc (w : Fin S.card → SampleSmall size label) :
        cc w = ((blockCompletions (P.run initial size (patch size pos fixed (stock ∘ w))) D.start D.stop).card:ℝ) := by
      unfold cc c countWord runWord
      change ((blockCompletions (P.run initial size (fillWord D.site base (label ∘ fillWord loc rep (fun j => (w j).val)))) D.start D.stop).card:ℝ) = _
      rw [D.split_clock_word size base label rep loc w]
      rfl
    have hz (w : Fin S.card → SampleSmall size label) :
        zz w = (virtualBlockScore (P.run initial size (patch size pos fixed (stock ∘ w))) D.start D.stop reserved:ℝ) := by
      unfold zz Z scoreWord runWord
      change (virtualBlockScore (P.run initial size (fillWord D.site base (label ∘ fillWord loc rep (fun j => (w j).val)))) D.start D.stop reserved:ℝ) = _
      rw [D.split_clock_word size base label rep loc w]
      rfl
    have hm : κ*mean cc ≤ mean zz+2*(g:ℝ)+25*(S.card/g:ℕ)*Real.sqrt (g:ℝ) := by
      rw [funext hc,funext hz]
      exact hs
    have hr : (25:ℝ)*(S.card/g:ℕ)*Real.sqrt (g:ℝ) ≤ 25*(h/g:ℕ)*Real.sqrt (g:ℝ) := by
      have hh : S.card ≤ h := by simpa using Finset.card_le_univ S
      have hn : ((S.card/g:ℕ):ℝ) ≤ (h/g:ℕ) := by exact_mod_cast Nat.div_le_div_right hh
      gcongr
    calc
      _ = mean (fun w => κ*cc w-zz w) := by
        symm
        exact mean_comp φ.symm (fun w => κ*c w.val-Z w.val)
      _ = κ*mean cc-mean zz := mean_sub_scale κ cc zz
      _ ≤ d := by dsimp [d]; linarith only [hm,hr]
  · have hc : c = fun _ => 0 := funext (fun w => by simp [c,D.no_small_count initial size base label he w])
    have hz : 0 ≤ mean Z := div_nonneg (Finset.sum_nonneg (fun _ _ => by dsimp [Z]; positivity)) (by positivity)
    rw [hc]
    simp only [mean,Finset.sum_const_zero,zero_div,mul_zero]
    exact add_nonneg hz hd

/-- U1-FULL-BLOCK. Collision is charged twice, for two scalar statistics
on the very same residual labelled population. No supplied boundedness
or independent estimate, and no conditioning on any later outcome. -/
theorem full_block_wor [Fintype A] {r : ℕ} (hr : 0 < r) (hh : h ≤ r) (initial : State) (size : A → ℝ)
    (base : Fin m → A) (label : Fin r ↪ A) (reserved : Finset A) (g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let c (w : Fin h → Fin r) : ℝ := D.countWord initial size base label w
    let Z (w : Fin h → Fin r) : ℝ := D.scoreWord initial size base label reserved w
    residualBlockKappa size label reserved * mean (fun π => c (prefixWord r h hh π).val) ≤
      mean (fun π => Z (prefixWord r h hh π).val)+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r := by
  let c (w : Fin h → Fin r) : ℝ := D.countWord initial size base label w
  let Z (w : Fin h → Fin r) : ℝ := D.scoreWord initial size base label reserved w
  let κ := residualBlockKappa size label reserved
  let E := (h:ℝ)*((h:ℝ)^2/r)
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hbounds (w : Fin h → Fin r) := D.word_bounds initial size base label reserved w
  have hc := mean_perm_prefix_error r h hr hh c h (by positivity) (fun w => ⟨by dsimp [c]; positivity,by
    dsimp [c]; exact_mod_cast (hbounds w).2⟩)
  have hz := mean_perm_prefix_error r h hr hh Z h (by positivity) (fun w => ⟨by dsimp [Z]; positivity,by
    dsimp [Z]; exact_mod_cast (hbounds w).1.trans (hbounds w).2⟩)
  let CW := mean (fun π => c (prefixWord r h hh π).val)
  let ZW := mean (fun π => Z (prefixWord r h hh π).val)
  have hCW : CW ≤ mean c+E := by
    have hx : -E ≤ mean c-CW := (abs_le.mp hc).1
    linarith only [hx]
  have hZW : mean Z ≤ ZW+E := by
    have hx : mean Z-ZW ≤ E := (abs_le.mp hz).2
    linarith only [hx]
  have hi : κ*mean c ≤ mean Z+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ) :=
    D.iid_full_block initial size base label reserved g hg hI hA
  have hk := residualBlockKappa_bounds size label reserved
  have hc' := mul_le_mul_of_nonneg_left hCW hk.1
  have he := mul_le_mul_of_nonneg_right hk.2 (show 0 ≤ E by dsimp [E]; positivity)
  have hE : E+E = 2*(h:ℝ)^3/r := by dsimp [E]; ring
  rw [mul_add] at hc'
  change κ*CW ≤ ZW+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r
  linarith only [hi,hc',he,hE,hZW]

end BlockWindow
end
end BFAsymptotic.WarmClock
