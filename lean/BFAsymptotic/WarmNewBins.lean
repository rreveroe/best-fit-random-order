import BFAsymptotic.WarmCalendarOmissions
import BFAsymptotic.WarmPolicyAccounting
import BFAsymptotic.WarmOfflineRows
import BFAsymptotic.WarmLSClock
import BFAsymptotic.WarmExpectedBudget

namespace BFAsymptotic
open BFShared WarmClock WarmSampling WarmLogged
open scoped Classical

noncomputable section

/-- Number of new boxes, excluding all boxes in the initial table. -/
def warmNewCount (J : Instance) (u : ℕ) (P : CausalPolicy (Label J) J.n u) (initial : State) (π : Order J) : ℕ :=
  (loads ((P.run initial J.size π).frame (J.n+u))).length-initial.length

private theorem uniform_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a => f a+g a) = mean f+mean g := by
  unfold mean
  rw [Finset.sum_add_distrib,add_div]

private theorem uniform_mul {A : Type*} [Fintype A] (r : ℝ) (f : A → ℝ) :
    mean (fun a => r*f a) = r*mean f := by
  unfold mean
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem uniform_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a => f a-g a) = mean f-mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib,sub_div]

private theorem small_large_card (J : Instance) : Fintype.card (SmallLabel J)+Fintype.card (LargeLabel J) = J.n := by
  have h := Fintype.card_subtype_compl (fun i : Label J => (1:ℝ)/2 < J.size i)
  rw [Fintype.card_fin] at h
  change Fintype.card {i : Label J // J.size i ≤ 1/2}+Fintype.card {i : Label J // 1/2 < J.size i} = J.n
  simp only [not_lt] at h
  have hh : Fintype.card {i : Label J // 1/2 < J.size i} ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Label J => (1:ℝ)/2 < J.size i)
  omega

set_option maxHeartbeats 1900000 in
/-- U1 for a nonempty regular-labelled instance. The only preconditions
are legality of the initial loads and the causal interference calendar.
The bound counts no old box. The remainder has an absolute constant. -/
theorem warm_new_bins (J : Instance) (u : ℕ) (P : CausalPolicy (Label J) J.n u) (initial : State)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) :
    permMean J (fun π => (warmNewCount J u P initial π:ℝ)) ≤
      (13/10:ℝ)*OfflineBudget J+2*(u:ℝ)+272*(1+(J.n:ℝ)^(7/8:ℝ)) := by
  let m := J.n
  let s := Fintype.card (SmallLabel J)
  let ell := Fintype.card (LargeLabel J)
  let H := ⌈(m:ℝ)^(3/8:ℝ)⌉₊
  let g := ⌈(H:ℝ)^(2/3:ℝ)⌉₊
  let K := m/H
  have hmp : 0 < (m:ℝ) := by exact_mod_cast J.n_pos
  have hH : 0 < H := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hmp _)
  have hg : 0 < g := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hH) _)
  have hA (a : Label J) : 0 < J.size a ∧ J.size a ≤ 1 := ⟨J.size_pos a,J.size_le_one a⟩
  obtain ⟨O⟩ := offline_rows J
  let D := OfflineBudget J
  have hab : (O.a:ℝ)+3*(O.b:ℝ) ≤ (s:ℝ) := by exact_mod_cast O.sizes_disjoint
  have hal : (O.a:ℝ) ≤ ell := by exact_mod_cast O.a_le_large
  have hD : (ell:ℝ)+((s:ℝ)-O.a-O.b)/2 ≤ D := by
    have h : 2*(ell:ℝ)+(s:ℝ) ≤ 2*(D:ℝ)+(O.a:ℝ)+(O.b:ℝ) := by exact_mod_cast O.pack_count
    linarith only [h]
  let I (π : Order J) := P.run initial J.size π
  let a (π : Order J) := warmTotals (book ((I π).frame (m+u)))
  let B (π : Order J) : ℝ := (a π).opens
  let U (π : Order J) : ℝ := (a π).gain
  let Sg (π : Order J) : ℝ := (a π).singleton
  let V (π : Order J) : ℝ := (a π).crossed
  let c (π : Order J) : ℝ := (a π).pairs
  let d (π : Order J) : ℝ := (a π).debit
  let C (π : Order J) := ∑ j : Fin K, ((blockCompletions (I π) (calendarStart P H j) (calendarStop P H j)).card:ℝ)
  let Z (π : Order J) := ∑ j : Fin K, (virtualBlockScore (I π) (calendarStart P H j) (calendarStop P H j) O.reserved:ℝ)
  have hl (π : Order J) : (I π).Legal := P.run_legal initial J.size π hI hA
  have hcount (π : Order J) := P.run_clock_counts initial J.size π
  have hbooks (π : Order J) :
      B π = warmNewCount J u P initial π ∧ d π ≤ u ∧ Sg π ≤ 1 ∧
      2*c π = (s:ℝ)-U π+2*V π-Sg π ∧ 2*B π+U π = 2*ell+2*d π+s+Sg π ∧ Sg π ≤ s := by
    obtain ⟨hr,he⟩ := hcount π
    have ht := clock_segment_exact (I π) (hl π) _ le_rfl
    rw [hr,he] at ht
    obtain ⟨hnew,_,_,_,hseed,hbox,hdebit⟩ := actual_slot_charge initial ((I π).frame (m+u)) m u hI ht
    have hp := clock_singleton_le_one (I π) (hl π)
    have hL : (a π).large = ell := P.run_large_count initial J.size π
    have hS : (a π).small = s := by
      have ho := ordinary_count initial ((I π).frame (m+u)) m u ht
      change (a π).large+(a π).small = m at ho
      have hv : s+ell = m := small_large_card J
      omega
    refine ⟨by dsimp only [B,warmNewCount]; exact_mod_cast hnew,by dsimp only [d]; exact_mod_cast hdebit,
      by dsimp only [Sg]; exact_mod_cast hp,?_,?_,?_⟩
    · change (a π).small = 2*(a π).pairs+(a π).stopped+(a π).singleton+(a π).other at hseed
      have h' : ((a π).small:ℝ) = 2*c π+((a π).stopped:ℝ)+Sg π+((a π).other:ℝ) := by
        dsimp only [Sg,c]; exact_mod_cast hseed
      have heq : U π = ((a π).other:ℝ)+((a π).stopped:ℝ)+2*V π := by simp [U,V,WarmTotals.gain]
      rw [hS] at h'
      linarith only [h',heq]
    · change 2*(a π).opens+(a π).gain = 2*(a π).large+2*(a π).debit+(a π).small+(a π).singleton at hbox
      rw [hL,hS] at hbox
      dsimp only [B,U,d,Sg]
      exact_mod_cast hbox
    · change (a π).small = 2*(a π).pairs+(a π).stopped+(a π).singleton+(a π).other at hseed
      rw [hS] at hseed
      have h : (a π).singleton ≤ s := by omega
      dsimp only [Sg]
      exact_mod_cast h
  have hd : mean d ≤ (u:ℝ) := (mean_mono (fun π => (hbooks π).2.1)).trans_eq (mean_const _)
  have hP : mean Sg ≤ 1 := (mean_mono (fun π => (hbooks π).2.2.1)).trans_eq (mean_const _)
  have hv : 0 ≤ mean V := by
    rw [← mean_const (X := Order J) 0]
    exact mean_mono (fun π => by dsimp [V]; positivity)
  have hbook : 2*mean B+mean U = 2*(ell:ℝ)+2*mean d+s+mean Sg := by
    have hb := congrArg mean (funext (fun π => (hbooks π).2.2.2.2.1))
    simp only [uniform_add,uniform_mul,mean_const] at hb
    linarith only [hb]
  have hseed : 2*mean c = (s:ℝ)-mean U+2*mean V-mean Sg := by
    have hh := congrArg mean (funext (fun π => (hbooks π).2.2.2.1))
    simp only [uniform_add,uniform_sub,uniform_mul,mean_const] at hh
    exact hh
  have hBs : permMean J (fun π => (warmNewCount J u P initial π:ℝ)) = mean B := by
    change mean (fun π => (warmNewCount J u P initial π:ℝ)) = mean B
    exact congrArg mean (funext (fun π => (hbooks π).1.symm))
  rw [hBs]
  have hRem : 0 ≤ 272*(1+(m:ℝ)^(7/8:ℝ)) := by positivity
  by_cases hs : s = 0
  · have hp : mean Sg = 0 := by
      have hh : Sg = fun _ => 0 := funext (fun π => by
        have h := (hbooks π).2.2.2.2.2
        rw [hs,Nat.cast_zero] at h
        exact le_antisymm h (by dsimp [Sg]; positivity))
      rw [hh,mean_const]
    have hu : 0 ≤ mean U := by
      rw [← mean_const (X := Order J) 0]
      exact mean_mono (fun π => by dsimp [U]; positivity)
    rw [hs,Nat.cast_zero,hp] at hbook
    have hD' : (ell:ℝ) ≤ D := by linarith only [hD,hab,show (0:ℝ) ≤ O.a by positivity,show (0:ℝ) ≤ O.b by positivity,show (s:ℝ) = 0 by simp [hs]]
    have hb := warm_bound_without_small ell D (mean B) (mean U) (mean d) u (by positivity) hD' hu hd (by positivity) (by linarith only [hbook])
    exact hb.trans (le_add_of_nonneg_right hRem)
  have hsp : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  obtain ⟨X,hX,hEdges⟩ := reserved_LS_mean_on_clock J O.a O.ls O.big O.lit O.reserved O.keeps
  let x (π : Order J) : ℝ := X π
  let κ := residualBlockKappa J.size (id : Label J → Label J) O.reserved
  have hκ := residualBlockKappa_bounds J.size (id : Label J → Label J) O.reserved
  have hκ' : 6*((O.b:ℝ)/s)^2 ≤ κ := O.kappa_lower J (Nat.pos_of_ne_zero hs)
  have hedges (π : Order J) : x π ≤ U π+(u:ℝ) ∧ x π+Z π ≤ 2*U π-2*V π+2*(u:ℝ)+(K:ℝ) := by
    let clock (j : Fin m) : Clock (I π) := P.calendar (.inl j)
    obtain ⟨E,hcard,hNo,hE⟩ := hEdges π (I π) clock P.chronological (P.run_on_regular initial J.size π) (fun _ => rfl)
    have hdist := P.run_distinct initial J.size π π.injective
    have hu : (I π).extraCount (I π).n ≤ u := (hcount π).2.le
    have hx := joint_clock_comparison (I π) (hl π) hdist O.reserved E ∅ u hu hNo
      (by constructor <;> simp) (fun b t h => ⟨(hE b t h).1,(hE b t h).2.1⟩) (by simp)
      (by intro b t ht; exact (hE b t (by simpa only [Finset.union_empty] using ht)).2.2)
    have hz := calendar_scores_charged (I π) (hl π) hdist (calendarStart P H) (calendarStop P H)
      (full_calendar_separated P H) O.reserved E u hu hNo hE
    have hxx : X π ≤ (a π).gain+u := by simpa only [Finset.card_empty,Nat.add_zero,hcard] using hx
    have hzz : (x π)+Z π ≤ U π+((a π).other:ℝ)+((a π).stopped:ℝ)+(u:ℝ)+(K:ℝ) := by
      dsimp only [x,Z,U]
      exact_mod_cast (by simpa only [hcard,Fintype.card_fin,Nat.add_assoc] using hz :
        X π+(∑ j : Fin K, virtualBlockScore (I π) (calendarStart P H j) (calendarStop P H j) O.reserved) ≤
        (a π).gain+(a π).other+(a π).stopped+u+K)
    refine ⟨by dsimp only [x,U]; exact_mod_cast hxx,?_⟩
    have heq : U π = ((a π).other:ℝ)+((a π).stopped:ℝ)+2*V π := by simp [U,V,WarmTotals.gain]
    have hu0 : 0 ≤ (u:ℝ) := by positivity
    linarith only [hzz,heq,hu0]
  have hKeep : mean x ≤ mean U+2*(u:ℝ) := by
    have h := mean_mono (fun π => (hedges π).1)
    rw [uniform_add,mean_const] at h
    linarith only [h,show 0 ≤ (u:ℝ) by positivity]
  have hJoint : mean x+mean Z ≤ 2*mean U-2*mean V+2*(u:ℝ)+(K:ℝ) := by
    have h := mean_mono (fun π => (hedges π).2)
    simp only [uniform_add,uniform_sub,uniform_mul,mean_const] at h
    exact h
  let εX := 20*(1+(O.a:ℝ)^(2/3:ℝ))
  let ω := (K:ℝ)*(2*(g:ℝ)+25*(H/g:ℕ)*Real.sqrt (g:ℝ)) + 2*(H:ℝ)^2*harmonicReal K+72*Real.sqrt (m:ℝ)
  let εZ := ω+K+H
  have hCal : κ*mean C ≤ mean Z+ω := by
    have h := full_calendar_mean P H g hH hg initial J.size O.reserved hI hA
    dsimp only [ω,κ,C,Z,I,K]
    dsimp only at h
    linarith only [h]
  have hmiss : mean c ≤ mean C+(K:ℝ)+(H:ℝ) := by
    have h (π : Order J) : c π ≤ C π+(K:ℝ)+(H:ℝ) := by
      have h₁ := P.calendar_birth_omissions H hH initial J.size π hI hA
      dsimp only at h₁
      have he : (allPairBirths (I π)).card = (a π).pairs := clock_pairs_eq_ledger (I π)
      rw [he] at h₁
      have h₂ := h₁.trans (Nat.add_le_add_left (Nat.mod_lt m hH).le _)
      dsimp only [c,C,K,I]
      exact_mod_cast h₂
    have h' := mean_mono h
    simp only [uniform_add,mean_const] at h'
    exact h'
  have hZ : 6*((O.b:ℝ)/s)^2*mean c-εZ ≤ mean Z := by
    have hc : 0 ≤ mean c := by
      rw [← mean_const (X := Order J) 0]
      exact mean_mono (fun π => by dsimp [c]; positivity)
    have h₁ := mul_le_mul_of_nonneg_right hκ' hc
    have h₂ := mul_le_mul_of_nonneg_left hmiss hκ.1
    rw [mul_add,mul_add] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hκ.2 (Nat.cast_nonneg (α:=ℝ) K)
    have h₄ := mul_le_mul_of_nonneg_right hκ.2 (Nat.cast_nonneg (α:=ℝ) H)
    dsimp only [εZ]
    linarith only [h₁,h₂,h₃,h₄,hCal]
  have heX : 0 ≤ εX := by dsimp [εX]; positivity
  have hharm : 0 ≤ harmonicReal K := Finset.sum_nonneg (fun j _ => by positivity)
  have heZ : 0 ≤ εZ := by
    unfold εZ ω
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) hharm)) (by positivity)) (by positivity)) (by positivity)
  have hb := warm_bound_of_joint_matches s ell O.a O.b D (mean U) (mean Sg) (mean d) (mean B) (mean c) (mean V)
    (mean x) (mean Z) u εX εZ K hsp (by positivity) (by positivity) hal hab hD hP hv (by positivity) hd heX heZ (by positivity)
    (by dsimp only [εX,x]; linarith only [hX]) hKeep hZ hJoint hseed hbook
  have hm : O.a ≤ m := by
    have hp := small_large_card J
    change s+ell=m at hp
    have hn := O.a_le_large
    change O.a ≤ ell at hn
    omega
  have hpow : (O.a:ℝ)^(2/3:ℝ) ≤ (m:ℝ)^(2/3:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
  have hN : ((H/g:ℕ):ℝ) ≤ (H:ℝ)/g+1 := by
    have hn : ((H/g:ℕ):ℝ)*(g:ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H g
    have hp : 0 < (g:ℝ) := by exact_mod_cast hg
    exact ((le_div_iff₀ hp).mpr hn).trans (by linarith)
  have hbig := uniform_calendar_remainder m J.n_pos (72*Real.sqrt (m:ℝ)) 72 (by norm_num) le_rfl
  dsimp only at hbig
  rw [show (200:ℝ)+72 = 272 by norm_num] at hbig
  change 20*(1+(m:ℝ)^(2/3:ℝ))+(K:ℝ)*(2*g+25*((H:ℝ)/g+1)*Real.sqrt (g:ℝ))+
    2*(H:ℝ)^2*harmonicReal K+72*Real.sqrt (m:ℝ)+(H:ℝ)+4*((K:ℝ)+1)+4 ≤ 272*(1+(m:ℝ)^(7/8:ℝ)) at hbig
  have he : εX+εZ+(K:ℝ)+2 ≤ 272*(1+(m:ℝ)^(7/8:ℝ)) := by
    have hM := mul_le_mul_of_nonneg_right hN (show 0 ≤ (K:ℝ)*25*Real.sqrt (g:ℝ) by positivity)
    dsimp only [εX,εZ,ω]
    nlinarith only [hM,hbig,hpow,Nat.cast_nonneg (α:=ℝ) K]
  change mean B ≤ (13/10:ℝ)*D+2*(u:ℝ)+272*(1+(m:ℝ)^(7/8:ℝ))
  linarith only [hb,he,hRem]

/-- The empty regular instance is treated without manufacturing a
`BFShared.Instance` with zero labels. Its restricted cost is zero and
only interference can add boxes. -/
theorem warm_new_bins_empty (u : ℕ) (P : CausalPolicy (Fin 0) 0 u) (initial : State)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) :
    let I := P.run initial Fin.elim0 Fin.elim0
    (loads (I.frame I.n)).length-initial.length ≤ u := by
  dsimp only
  let I := P.run initial Fin.elim0 Fin.elim0
  have hl := P.run_legal initial Fin.elim0 Fin.elim0 hI (fun a => a.elim0)
  obtain ⟨h₁,h₂⟩ := P.run_clock_counts initial Fin.elim0 Fin.elim0
  have ht := clock_segment_exact I hl I.n le_rfl
  change I.regularCount I.n = 0 at h₁
  change I.extraCount I.n = u at h₂
  rw [h₁,h₂] at ht
  obtain ⟨hb,_,_,_,hs,hr,hd⟩ := actual_slot_charge initial (I.frame I.n) 0 u hI ht
  have ht' := ordinary_count initial (I.frame I.n) 0 u ht
  let a := warmTotals (book (I.frame I.n))
  change a.large+a.small = 0 at ht'
  change a.small = 2*a.pairs+a.stopped+a.singleton+a.other at hs
  change 2*a.opens+a.gain = 2*a.large+2*a.debit+a.small+a.singleton at hr
  change a.debit ≤ u at hd
  change a.opens = _ at hb
  change (loads (I.frame I.n)).length-initial.length ≤ u
  omega

end
end BFAsymptotic
