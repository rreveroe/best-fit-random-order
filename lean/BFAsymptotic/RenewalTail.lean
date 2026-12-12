import BFAsymptotic.RenewalMax
import Mathlib.Tactic.FieldSimp

namespace BFAsymptotic
open CycleLaw

private theorem mass_const_test {A : Type*} (p : CycleLaw A) (Q : Prop) :
    p.mass (fun _ => Q) = indicator (fun _ : Unit => Q) () := by
  have he : (indicator (fun _ : A => Q)) = fun _ => indicator (fun _ : Unit => Q) () := by
    funext x
    rfl
  rw [mass, he, p.average_const]

/-- Each coordinate of the finite product has the original law. -/
theorem iid_coordinate_mass {A : Type*} (p : CycleLaw A) (n : ℕ) (i : Fin n) (E : A → Prop) :
    (p.iid n).mass (fun w => E (w i)) = p.mass E := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iid_mass_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, mass_const_test]
      rfl
    | succ j => simp only [Fin.cons_succ, ih, p.average_const]

private theorem mass_finite_union {A I : Type*} (p : CycleLaw A) (s : Finset I) (E : I → A → Prop) :
    p.mass (fun w => ∃ i ∈ s, E i w) ≤ ∑ i ∈ s, p.mass (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [p.mass_false (fun _ h => by simp at h), Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have he : (fun w => ∃ i ∈ insert a s, E i w) =
        (fun w => E a w ∨ ∃ i ∈ s, E i w) := by
      funext w
      apply propext
      simp [Finset.mem_insert, or_and_right, exists_or]
    rw [he]
    exact (p.mass_or_le_add _ _).trans (add_le_add_left ih _)

/-- L4-LENGTH: exponential Markov for one length, followed by a union bound
on the deterministic horizon. The index of the unfinished cycle may be random. -/
theorem iid_length_tail {A : Type*} (p : CycleLaw A) (T : A → ℝ) (a M : ℝ) (ha : 0 ≤ a)
    (hT : Summable (fun v => p.weight v * Real.exp (a*T v)))
    (hM : p.average (fun v => Real.exp (a*T v)) ≤ M) (N : ℕ) (r : ℝ) :
    (p.iid N).mass (fun w => ∃ i : Fin N, r < T (w i)) ≤ (N : ℝ)*M*Real.exp (-a*r) := by
  let b := Real.exp (-a*r)
  have hpos : 0 ≤ b := Real.exp_nonneg _
  have hs : Summable (fun v => p.weight v * (b * Real.exp (a*T v))) := by
    simpa only [mul_left_comm (p.weight _)] using hT.mul_left b
  have hpoint (v : A) : indicator (fun v => r < T v) v ≤ b * Real.exp (a*T v) := by
    by_cases h : r < T v
    · rw [indicator_yes (E := fun v => r < T v) h]
      dsimp [b]
      rw [← Real.exp_add, show -a*r+a*T v = a*(T v-r) by ring]
      exact Real.one_le_exp (mul_nonneg ha (sub_nonneg.mpr h.le))
    · rw [indicator_no (E := fun v => r < T v) h]
      exact mul_nonneg hpos (Real.exp_nonneg _)
  have hsingle : p.mass (fun v => r < T v) ≤ M*b := by
    refine (p.average_le hpoint (p.indicator_summable _) hs).trans ?_
    unfold average
    simp_rw [mul_left_comm (p.weight _), tsum_mul_left]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hM hpos
  have hu := mass_finite_union (p.iid N) (Finset.univ : Finset (Fin N)) (fun i w => r < T (w i))
  have hu' : (p.iid N).mass (fun w => ∃ i, r < T (w i)) ≤
      ∑ i : Fin N, (p.iid N).mass (fun w => r < T (w i)) := by
    simpa only [Finset.mem_univ, true_and] using hu
  refine hu'.trans ?_
  have hcoord (i : Fin N) : (p.iid N).mass (fun w => r < T (w i)) = p.mass (fun v => r < T v) :=
    iid_coordinate_mass p N i (fun v => r < T v)
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg N)

/-- The prefix expressed with natural indices agrees with the tuple prefix.
The extension outside the valid index set is never used. -/
theorem cyclePrefix_eq_sum_range {A : Type*} {N : ℕ} (z : A → ℝ) (w : Fin N → A) (g : ℕ → ℝ)
    (hg : ∀ j : Fin N, g j.val = z (w j)) (k : ℕ) (hk : k ≤ N) :
    cyclePrefix z w k = ∑ j ∈ Finset.range k, g j := by
  induction k with
  | zero => simp [cyclePrefix]
  | succ k ih =>
    have h : k < N := hk
    have hl : k < (List.ofFn w |>.map z).length := by simpa using h
    unfold cyclePrefix
    simp only [List.map_take]
    rw [List.sum_take_succ _ _ hl, Finset.sum_range_succ]
    have hprev := ih (Nat.le_of_succ_le hk)
    unfold cyclePrefix at hprev
    rw [List.map_take] at hprev
    rw [hprev]
    congr 1
    simp only [List.getElem_map, List.getElem_ofFn]
    exact (hg ⟨k,h⟩).symm

/-- A deterministic certificate that a cost at time `n` is the cost of a
complete-cycle prefix and a residual portion of the next cycle. -/
def HasRenewalSlice {A : Type*} (T G : A → ℝ) (n : ℕ) (w : Fin (n+1) → A) (B : ℝ) : Prop :=
  ∃ (k : Fin (n+1)) (tailTime tailCost : ℝ),
    (n : ℝ) = cyclePrefix T w k.val + tailTime ∧
    B = cyclePrefix G w k.val + tailCost ∧
    0 ≤ tailCost ∧ tailCost ≤ tailTime ∧ tailTime ≤ T (w k)

private theorem good_slice_le {A : Type*} (T G : A → ℝ) (n : ℕ) (w : Fin (n+1) → A) (B b r : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h : HasRenewalSlice T G n w B)
    (hpre : ∀ k ≤ n, |cyclePrefix (fun a => G a - b*T a) w k| ≤ r)
    (hlen : ∀ i, T (w i) ≤ r) : |B - b*n| ≤ r+r := by
  classical
  obtain ⟨k,t,c,ht,hc,hc0,hct,htk⟩ := h
  let len (j : ℕ) : ℝ := if h : j < n+1 then T (w ⟨j,h⟩) else 0
  let gain (j : ℕ) : ℝ := if h : j < n+1 then G (w ⟨j,h⟩) else 0
  have hlen' (j : Fin (n+1)) : len j.val = T (w j) := dif_pos j.isLt
  have hgain' (j : Fin (n+1)) : gain j.val = G (w j) := dif_pos j.isLt
  refine renewal_cut_deviation len gain k.val b n B t c r r hb0 hb1 ?_ ?_ hc0 hct ?_ ?_ ?_
  · rw [← cyclePrefix_eq_sum_range T w len hlen' _ k.isLt.le]; exact ht
  · rw [← cyclePrefix_eq_sum_range G w gain hgain' _ k.isLt.le]; exact hc
  · simpa only [hlen'] using htk
  · simpa only [hlen'] using hlen k
  · rw [← cyclePrefix_eq_sum_range (fun a => G a-b*T a) w (fun j => gain j-b*len j)
        (fun j => by simp only [hlen', hgain']) _ k.isLt.le]
    exact hpre k.val (Nat.le_of_lt_succ k.isLt)

private theorem iid_mass_initial_prefix {A : Type*} (p : CycleLaw A) (N : ℕ)
    (E : (Fin N → A) → Prop) :
    (p.iid (N+1)).mass (fun w => E (fun j => w j.castSucc)) = (p.iid N).mass E := by
  induction N with
  | zero =>
    let w : Fin 0 → A := fun j => j.elim0
    have h (w' : Fin 0 → A) : w' = w := Subsingleton.elim _ _
    have he₁ : (fun u : Fin 1 → A => E (fun j => u j.castSucc)) = fun _ => E w := by
      funext u; exact congrArg E (h (fun j => u j.castSucc))
    have he₀ : E = fun _ => E w := by funext u; rw [h u]
    rw [he₁, he₀, mass_const_test, mass_const_test]
  | succ N ih =>
    rw [iid_mass_succ, iid_mass_succ]
    congr 1
    funext a
    have hf (w : Fin (N+1) → A) :
        (fun j : Fin (N+1) => (@Fin.cons (N+1) (fun _ => A) a w) j.castSucc) =
          @Fin.cons N (fun _ => A) a (fun j : Fin N => w j.castSucc) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · simp only [Fin.castSucc_succ, Fin.cons_succ]
    simp only [hf]
    exact ih (fun w => E (Fin.cons a w))

private theorem cyclePrefix_take_last {A : Type*} (z : A → ℝ) (N : ℕ)
    (w : Fin (N+1) → A) (k : ℕ) (hk : k ≤ N) :
    cyclePrefix z (fun i : Fin N => w i.castSucc) k = cyclePrefix z w k := by
  classical
  let g (j : ℕ) := if h : j < N+1 then z (w ⟨j,h⟩) else 0
  have hg (j : Fin (N+1)) : g j.val = z (w j) := dif_pos j.isLt
  rw [cyclePrefix_eq_sum_range z _ g (fun i => hg i.castSucc) k hk,
      cyclePrefix_eq_sum_range z w g hg k (hk.trans (Nat.le_succ _))]

/-- L4-JOIN: combines the two maximal controls with the deterministic cut,
using only the independent product law of complete cycle outcomes.
The starting input must separately be shown to realize `HasRenewalSlice`. -/
theorem iid_renewal_slice_tail {A : Type*} (p : CycleLaw A) (T G : A → ℝ) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) (B : (Fin (n+1) → A) → ℝ)
    (hB : ∀ w, HasRenewalSlice T G n w (B w))
    (a M θ d r : ℝ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hd : 0 ≤ d)
    (hT : Summable (fun v => p.weight v * Real.exp (a*T v)))
    (hM : p.average (fun v => Real.exp (a*T v)) ≤ M)
    (hsPos : Summable (fun v => p.weight v * Real.exp (θ*(G v-b*T v))))
    (hsNeg : Summable (fun v => p.weight v * Real.exp ((-θ)*(G v-b*T v))))
    (hmPos : p.average (fun v => Real.exp (θ*(G v-b*T v))) ≤ Real.exp d)
    (hmNeg : p.average (fun v => Real.exp ((-θ)*(G v-b*T v))) ≤ Real.exp d) :
    (p.iid (n+1)).mass (fun w => r+r < |B w - b*n|) ≤
      2*Real.exp (d*n-θ*r) + ((n+1 : ℕ) : ℝ)*M*Real.exp (-a*r) := by
  classical
  let E (w : Fin (n+1) → A) := ∃ k ≤ n, r < |cyclePrefix (fun v => G v-b*T v) w k|
  let F (w : Fin (n+1) → A) := ∃ i, r < T (w i)
  have hcover (w : Fin (n+1) → A) (h : r+r < |B w-b*n|) : E w ∨ F w := by
    by_contra hn
    have hno := not_or.mp hn
    have hgood := good_slice_le T G n w (B w) b r hb0 hb1 (hB w)
      (fun k hk => le_of_not_gt (fun ht => hno.1 ⟨k,hk,ht⟩)) (fun i => le_of_not_gt (fun ht => hno.2 ⟨i,ht⟩))
    exact (not_lt_of_ge hgood) h
  have hP : (p.iid (n+1)).mass E ≤ 2*Real.exp (d*n-θ*r) := by
    let E₀ (w : Fin n → A) := ∃ k ≤ n, r < |cyclePrefix (fun v => G v-b*T v) w k|
    have he : E = fun w => E₀ (fun i => w i.castSucc) := by
      funext w
      apply propext
      constructor <;> rintro ⟨k,hk,h⟩ <;> refine ⟨k,hk,?_⟩
      · simpa only [cyclePrefix_take_last _ n w k hk] using h
      · simpa only [cyclePrefix_take_last _ n w k hk] using h
    rw [he, iid_mass_initial_prefix]
    exact iid_prefix_abs_exp p _ θ d hθ hd hsPos hsNeg hmPos hmNeg n r
  calc
    _ ≤ (p.iid (n+1)).mass (fun w => E w ∨ F w) := (p.iid (n+1)).mass_mono hcover
    _ ≤ (p.iid (n+1)).mass E + (p.iid (n+1)).mass F := (p.iid (n+1)).mass_or_le_add E F
    _ ≤ _ := add_le_add hP (iid_length_tail p T a M ha hT hM (n+1) r)

/-- A uniform Gaussian coefficient for cycle laws with the given moment
parameters; it does not depend on the distribution or the horizon. -/
noncomputable def renewalGaussian (a M : ℝ) : ℝ := min (a/2) (1/(2*(1+8*M/a^2)))/8

/-- L4-GAUSS: the full two-term deviation bound on the independent-cycle
product. The deterministic reconstruction from original arrival words is
an explicit separate input, not an assumption about the fixed shuffle. -/
theorem iid_renewal_gaussian_tail {A : Type*} (p : CycleLaw A) (T G : A → ℝ) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) (hn : 0 < n) (B : (Fin (n+1) → A) → ℝ)
    (hB : ∀ w, HasRenewalSlice T G n w (B w))
    (a M : ℝ) (ha : 0 < a) (hM₀ : 0 ≤ M)
    (hT : Summable (fun v => p.weight v * Real.exp (a*T v)))
    (hM : p.average (fun v => Real.exp (a*T v)) ≤ M)
    (hZ : Summable (fun v => p.weight v * (G v-b*T v)))
    (hzero : p.average (fun v => G v-b*T v) = 0)
    (hdom : ∀ v, |G v-b*T v| ≤ T v)
    (x : ℝ) (hx₀ : 0 ≤ x) (hxₙ : x ≤ n) :
    0 < renewalGaussian a M ∧
    (p.iid (n+1)).mass (fun w => x < |B w - b*n|) ≤
      2 * Real.exp (-(renewalGaussian a M)*x^2/n) +
        ((n+1 : ℕ) : ℝ)*M*Real.exp (-(a/2)*x) := by
  let C := 8*M/a^2
  let η := min (a/2) (1/(2*(1+C)))
  let r := x/2
  let θ := η*r/n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < 2*(1+C) := by positivity
  have hη : 0 < η := lt_min (by positivity) (one_div_pos.mpr hden)
  have hηA : η ≤ a/2 := min_le_left _ _
  have hηC : C*η ≤ 1/2 := by
    have hu : η ≤ 1/(2*(1+C)) := min_le_right _ _
    have hv := (le_div_iff₀ hden).mp hu
    have he := mul_nonneg hη.le (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith only [hv, he]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrn : r ≤ n := by dsimp [r]; linarith
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθA : |θ| ≤ a/2 := by
    rw [abs_of_nonneg hθ]
    exact ((div_le_iff₀ hn').mpr (mul_le_mul_of_nonneg_left hrn hη.le)).trans hηA
  let Z (v : A) := G v-b*T v
  obtain ⟨hpS,hp⟩ := centered_cycle_mgf p T Z a M θ ha hdom hZ hzero hT hM hθA
  obtain ⟨hmS,hm⟩ := centered_cycle_mgf p T Z a M (-θ) ha hdom hZ hzero hT hM (by simpa only [abs_neg] using hθA)
  have htail := iid_renewal_slice_tail p T G b hb0 hb1 n B hB a M θ (C*θ^2) r ha.le hθ (by positivity)
    hT hM hpS hmS hp (by simpa only [neg_sq] using hm)
  have hGaussian : 0 < renewalGaussian a M := div_pos hη (by norm_num)
  refine ⟨hGaussian, ?_⟩
  have he : r+r=x := by dsimp [r]; ring
  have hl : -a*r = -(a/2)*x := by dsimp [r]; ring
  rw [he, hl] at htail
  refine htail.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) _)
  have hcoef : (C*η-1) ≤ -(1/2 : ℝ) := by linarith only [hηC]
  calc
    _ = (C*η-1)*η*(r^2/n) := by dsimp [θ]; field_simp [hn'.ne']
    _ ≤ (-(1/2 : ℝ))*η*(r^2/n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hη.le) (by positivity)
    _ = _ := by change _ = -(η/8)*x^2/n; dsimp [r]; ring

/-- The renewal rate is computed from the complete-cycle law. -/
noncomputable def cycleRate {A : Type*} (p : CycleLaw A) (T G : A → ℝ) : ℝ :=
  p.average G / p.average T

/-- A positive unit lower bound on cycle length and `0 ≤ G ≤ T` discharge
all centering and summability requirements from the single length moment. -/
theorem cycle_rate_centered {A : Type*} (p : CycleLaw A) (T G : A → ℝ) (a : ℝ)
    (ha : 0 < a) (hOne : ∀ v, 1 ≤ T v) (hG0 : ∀ v, 0 ≤ G v) (hGT : ∀ v, G v ≤ T v)
    (hExp : Summable (fun v => p.weight v * Real.exp (a*T v))) :
    let b := cycleRate p T G
    0 ≤ b ∧ b ≤ 1 ∧
      Summable (fun v => p.weight v * (G v-b*T v)) ∧
      p.average (fun v => G v-b*T v) = 0 ∧ ∀ v, |G v-b*T v| ≤ T v := by
  have hT0 (v : A) : 0 ≤ T v := zero_le_one.trans (hOne v)
  have hTs : Summable (fun v => p.weight v * T v) := by
    apply Summable.of_nonneg_of_le (fun v => mul_nonneg (p.nonneg v) (hT0 v)) _ (hExp.mul_right a⁻¹)
    intro v
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg v)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ ha).mpr
    have h' := Real.add_one_le_exp (a*T v)
    linarith only [h']
  have hGs : Summable (fun v => p.weight v * G v) :=
    Summable.of_nonneg_of_le (fun v => mul_nonneg (p.nonneg v) (hG0 v))
      (fun v => mul_le_mul_of_nonneg_left (hGT v) (p.nonneg v)) hTs
  have hT' : 1 ≤ p.average T := by
    rw [← p.average_const 1]
    exact p.average_le hOne (p.summable.mul_right 1) hTs
  have hTpos : 0 < p.average T := zero_lt_one.trans_le hT'
  let b := cycleRate p T G
  have hb0 : 0 ≤ b := div_nonneg (tsum_nonneg (fun v => mul_nonneg (p.nonneg v) (hG0 v))) hTpos.le
  have hb1 : b ≤ 1 := (div_le_one hTpos).mpr (p.average_le hGT hGs hTs)
  have hs : Summable (fun v => p.weight v * (G v-b*T v)) := by
    simp_rw [mul_sub, mul_left_comm (p.weight _)]
    exact hGs.sub (hTs.mul_left b)
  have hz : p.average (fun v => G v-b*T v) = 0 := by
    unfold average
    simp_rw [mul_sub, mul_left_comm (p.weight _)]
    rw [hGs.tsum_sub (hTs.mul_left b), tsum_mul_left]
    change p.average G - b * p.average T = 0
    dsimp [b, cycleRate]
    rw [div_mul_cancel₀ _ hTpos.ne', sub_self]
  refine ⟨hb0, hb1, hs, hz, fun v => ?_⟩
  have hbT0 := mul_nonneg hb0 (hT0 v)
  have hbT1 : b*T v ≤ T v := by simpa using mul_le_mul_of_nonneg_right hb1 (hT0 v)
  exact abs_le.mpr ⟨by linarith only [hG0 v, hbT1], by linarith only [hGT v, hbT0]⟩

/-- The two-term tail using the rate of a genuine complete-cycle law, with
no additional centering or quadratic mgf hypotheses. -/
theorem iid_renewal_cycle_tail {A : Type*} (p : CycleLaw A) (T G : A → ℝ)
    (hOne : ∀ v, 1 ≤ T v) (hG0 : ∀ v, 0 ≤ G v) (hGT : ∀ v, G v ≤ T v)
    (n : ℕ) (hn : 0 < n) (B : (Fin (n+1) → A) → ℝ)
    (hB : ∀ w, HasRenewalSlice T G n w (B w))
    (a M : ℝ) (ha : 0 < a)
    (hExp : Summable (fun v => p.weight v * Real.exp (a*T v)))
    (hM : p.average (fun v => Real.exp (a*T v)) ≤ M)
    (x : ℝ) (hx₀ : 0 ≤ x) (hxₙ : x ≤ n) :
    0 < renewalGaussian a M ∧
    (p.iid (n+1)).mass (fun w => x < |B w - cycleRate p T G*n|) ≤
      2 * Real.exp (-(renewalGaussian a M)*x^2/n) +
        ((n+1 : ℕ) : ℝ)*M*Real.exp (-(a/2)*x) := by
  have hM0 := (tsum_nonneg (fun v => mul_nonneg (p.nonneg v) (Real.exp_nonneg (a*T v)))).trans hM
  obtain ⟨hb0,hb1,hs,hz,hdom⟩ := cycle_rate_centered p T G a ha hOne hG0 hGT hExp
  exact iid_renewal_gaussian_tail p T G _ hb0 hb1 n hn B hB a M ha hM0 hExp hM hs hz hdom x hx₀ hxₙ

end BFAsymptotic
