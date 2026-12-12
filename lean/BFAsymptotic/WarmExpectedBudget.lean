import BFAsymptotic.WarmScalar

namespace BFAsymptotic

/-- Joint warm-start accounting at the level of averages. The matching
estimates and the charged union inequality are explicit premises: this
lemma does not assume any stochastic comparison or index deletion is valid
for a physical trace. In particular it retains the `2u` interference term. -/
theorem warm_bound_of_joint_matches (s ell a b D U P d B c V X Z u eX eZ ecut : ℝ)
    (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hal : a ≤ ell) (hab : a + 3*b ≤ s)
    (hD : ell + (s-a-b)/2 ≤ D) (hP : P ≤ 1) (hV : 0 ≤ V) (hu : 0 ≤ u) (hd : d ≤ u)
    (heX : 0 ≤ eX) (heZ : 0 ≤ eZ) (hecut : 0 ≤ ecut)
    (hX : a-eX ≤ X) (hkeep : X ≤ U+2*u)
    (hZ : 6*(b/s)^2*c-eZ ≤ Z)
    (hjoint : X+Z ≤ 2*U-2*V+2*u+ecut)
    (hseed : 2*c = s-U+2*V-P)
    (hbook : 2*B+U = 2*ell+2*d+s+P) :
    B ≤ (13/10)*D + 2*u + (eX+eZ+ecut+2)/2 := by
  let y := b/s
  let t := 3*y^2
  let err := 2*u+eX+eZ+ecut+1
  have hy : 0 ≤ y := div_nonneg hb hs.le
  have hy' : y ≤ 1/3 := (div_le_iff₀ hs).mpr (by linarith)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    have hq := mul_le_mul_of_nonneg_right hy' hy
    nlinarith only [hq, hy']
  have htden : 0 < 2+t := by linarith
  have hterr : 0 ≤ t*err := mul_nonneg ht₀ (by dsimp [err]; positivity)
  have htV : 0 ≤ t*V := mul_nonneg ht₀ hV
  have htP : t*P ≤ t := by simpa using mul_le_mul_of_nonneg_left hP ht₀
  have hZ' : 2*t*c-eZ ≤ Z := by dsimp [t,y]; linarith only [hZ]
  have hs' := congrArg (fun x : ℝ => t*x) hseed
  change t*(2*c) = t*(s-U+2*V-P) at hs'
  have hmix : a+t*s ≤ (U+err)*(2+t) := by
    dsimp [err] at hterr ⊢
    nlinarith only [hX,hZ',hjoint,hs',ht₁,htV,hV,htP,hterr,hu,heX,heZ,hecut]
  have hx₁ : s*(a/s) ≤ U+err := by
    have h : s*(a/s) = a := by rw [mul_comm, div_mul_cancel₀ _ hs.ne']
    rw [h]
    dsimp [err]
    linarith only [hX,hkeep,heZ,hecut]
  have hx₂ : s*((a/s+t)/(2+t)) ≤ U+err := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ htden).mpr
    have he : s*(a/s+t) = a+t*s := by
      rw [mul_add, mul_comm s (a/s), div_mul_cancel₀ _ hs.ne', mul_comm s t]
    rw [he]
    exact hmix
  have hU : s*max (a/s) ((a/s+3*(b/s)^2)/(2+3*(b/s)^2)) - err ≤ U := by
    change s*max (a/s) ((a/s+t)/(2+t)) - err ≤ U
    rcases le_total (a/s) ((a/s+t)/(2+t)) with h | h
    · rw [max_eq_right h]
      linarith only [hx₂]
    · rw [max_eq_left h]
      linarith only [hx₁]
  have hB := warm_bound_from_matching s ell a b D U P d B err hs hb hal hab hD hP hU hbook
  dsimp [err] at hB
  linarith only [hB,hd]

/-- Without small requests, the path accounting needs no matching credit.
The old boxes are not included in `B`. -/
theorem warm_bound_without_small (ell D B U d u : ℝ)
    (hell : 0 ≤ ell) (hD : ell ≤ D) (hU : 0 ≤ U) (hd : d ≤ u) (hu : 0 ≤ u)
    (hbook : 2*B+U = 2*ell+2*d) : B ≤ (13/10)*D+2*u := by
  linarith

end BFAsymptotic
