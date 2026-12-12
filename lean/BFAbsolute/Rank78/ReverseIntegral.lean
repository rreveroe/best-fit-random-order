import BFAbsolute.Rank78.ReverseMax
import Mathlib.Tactic.Ring.RingNF

/-! Exact finite layer cake for the reverse clock. Between consecutive breakpoints,
midpoint quadrature integrates both the tail steps and the terminal hinges exactly.
The proof uses differences of primitives rather than introducing a measure. -/

namespace BFAbsolute.Rank78

noncomputable section

private theorem le_of_between_breaks (S : Finset ℝ) (P : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ S, ¬ (u < t ∧ t < v)) → P u ≤ P v) : P a ≤ P b := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty => exact h a b le_rfl hab le_rfl (by simp)
  | @insert c S _ ih =>
    by_cases hc : a < c ∧ c < b
    · refine (ih a c hc.1.le ?_).trans (ih c b hc.2.le ?_)
      · intro u v hau huv hvc hS
        apply h u v hau huv (hvc.trans hc.2.le)
        intro t ht hmid
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (not_lt_of_ge hvc) hmid.2
        · exact hS t ht hmid
      · intro u v hcu huv hvb hS
        apply h u v (hc.1.le.trans hcu) huv hvb
        intro t ht hmid
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (not_lt_of_ge hcu) hmid.1
        · exact hS t ht hmid
    · apply ih a b hab
      intro u v hau huv hvb hS
      apply h u v hau huv hvb
      intro t ht hmid
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hc ⟨hau.trans_lt hmid.1, hmid.2.trans_le hvb⟩
      · exact hS t ht hmid

private theorem hinge_midpoint {a b t : ℝ} (hab : a < b) (ht : ¬ (a < t ∧ t < b)) :
    -((max 0 (t - b)) ^ 2) / 2 - (-((max 0 (t - a)) ^ 2) / 2) =
      (b - a) * max 0 (t - (a + b) / 2) := by
  by_cases hta : t ≤ a
  · have htb : t ≤ b := hta.trans hab.le
    have htm : t ≤ (a + b) / 2 := by linarith only [hta, hab]
    simp [max_eq_left (sub_nonpos.mpr hta), max_eq_left (sub_nonpos.mpr htb),
      max_eq_left (sub_nonpos.mpr htm)]
  · have htb : b ≤ t := le_of_not_gt (fun h => ht ⟨lt_of_not_ge hta, h⟩)
    have hta' : a ≤ t := hab.le.trans htb
    have htm : (a + b) / 2 ≤ t := by linarith only [htb, hab]
    rw [max_eq_right (sub_nonneg.mpr htb), max_eq_right (sub_nonneg.mpr hta'),
      max_eq_right (sub_nonneg.mpr htm)]
    ring

/-- Integrate an all-height hinge bound under normalized counting. This only uses the
supplied tail inequality, not any assertion about the law of a maximum from its mean. -/
theorem finiteMean_pos_le_hinge_sq_of_tail {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (M T : Ω → ℝ) {d : ℝ} (hd : 0 < d)
    (htail : ∀ u : ℝ, 0 ≤ u →
      d * finiteMean (finiteIndicator (fun x => u ≤ M x)) ≤
        finiteMean (fun x => max 0 (T x - u))) :
    finiteMean (fun x => max 0 (M x)) ≤
      finiteMean (fun x => (max 0 (T x)) ^ 2) / (2 * d) := by
  classical
  let S : Finset ℝ := Finset.univ.image M ∪ Finset.univ.image T
  let B : ℝ := ∑ x, max 0 (M x)
  let P (u : ℝ) : ℝ := ∑ x, (-((max 0 (T x - u)) ^ 2) / 2 - d * min u (max 0 (M x)))
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ => le_max_left _ (M x)
  have hBx (x : Ω) : max 0 (M x) ≤ B :=
    Finset.single_le_sum (fun y _ => le_max_left _ (M y)) (Finset.mem_univ x)
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hP : P 0 ≤ P B := by
    refine le_of_between_breaks S P 0 B hB ?_
    intro a b ha hab _ hS
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    let u : ℝ := (a + b) / 2
    have hau : a < u := by dsimp [u]; linarith only [hab]
    have hub : u < b := by dsimp [u]; linarith only [hab]
    have h := htail u (ha.trans hau.le)
    unfold finiteMean at h
    rw [← mul_div_assoc] at h
    have hsum := (div_le_div_iff_of_pos_right hcard).mp h
    have hclip (x : Ω) : min b (max 0 (M x)) - min a (max 0 (M x)) =
        (b - a) * finiteIndicator (fun y => u ≤ M y) x := by
      have hMx : ¬ (a < M x ∧ M x < b) :=
        hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem M (Finset.mem_univ x)))
      by_cases hxa : M x ≤ a
      · have hmax : max 0 (M x) ≤ a := max_le ha hxa
        rw [min_eq_right (hmax.trans hab.le), min_eq_right hmax,
          finiteIndicator_of_neg (E := fun y => u ≤ M y) (x := x) (not_le_of_gt (hxa.trans_lt hau)), sub_self, mul_zero]
      · have hbx : b ≤ M x := le_of_not_gt (fun hh => hMx ⟨lt_of_not_ge hxa, hh⟩)
        have hbmax : b ≤ max 0 (M x) := hbx.trans (le_max_right _ _)
        rw [min_eq_left hbmax, min_eq_left (hab.le.trans hbmax),
          finiteIndicator_of_pos (E := fun y => u ≤ M y) (x := x) (hub.le.trans hbx), mul_one]
    have hdelta : P b - P a = (b - a) *
        ((∑ x, max 0 (T x - u)) - d * ∑ x, finiteIndicator (fun y => u ≤ M y) x) := by
      dsimp only [P]
      rw [← Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, ← mul_assoc,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hTx := hS (T x)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem T (Finset.mem_univ x)))
      calc
        _ = (-((max 0 (T x - b)) ^ 2) / 2 - (-((max 0 (T x - a)) ^ 2) / 2)) -
            d * (min b (max 0 (M x)) - min a (max 0 (M x))) := by ring
        _ = _ := by
          rw [hinge_midpoint hab hTx, hclip x]
          dsimp only [u]
          ring
    apply sub_nonneg.mp
    rw [hdelta]
    exact mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hsum)
  have hp0 : P 0 = -((∑ x, (max 0 (T x)) ^ 2) / 2) := by
    dsimp only [P]
    simp only [sub_zero, min_eq_left (le_max_left (0 : ℝ) _), mul_zero, neg_div,
      Finset.sum_neg_distrib, Finset.sum_div]
  have hpB : P B ≤ -(d * ∑ x, max 0 (M x)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    dsimp only [P]
    apply Finset.sum_le_sum
    intro x _
    rw [min_eq_right (hBx x)]
    linarith only [sq_nonneg (max 0 (T x - B))]
  have hpaid : d * (∑ x, max 0 (M x)) ≤ (∑ x, (max 0 (T x)) ^ 2) / 2 := by
    have h := hP.trans hpB
    rw [hp0] at h
    linarith only [h]
  unfold finiteMean
  rw [div_div, mul_comm (Fintype.card Ω : ℝ) (2 * d), ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hd)).mpr
  calc
    _ = 2 * (d * ∑ x, max 0 (M x)) := by ring
    _ ≤ 2 * ((∑ x, (max 0 (T x)) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hpaid (by norm_num)
    _ = _ := by ring

private theorem clockWindow_nonempty (l r : ℕ) :
    (Finset.univ : Finset (Fin (r - l + 1))).Nonempty :=
  ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩

/-- Maximum of the shifted, normalized reverse path over all aligned cutoffs. -/
def reverseClockMax {n m : ℕ} (l r : ℕ) (w : Fin n → ℝ) (L : ℝ) (x : Fin n → Fin m) : ℝ :=
  Finset.univ.sup' (clockWindow_nonempty l r) (fun i =>
    ((l : ℝ) / ((r - i.val : ℕ) : ℝ)) * clockWeightedPrefix w x (r - i.val) + L)

theorem le_reverseClockMax_iff {n m l r : ℕ} (w : Fin n → ℝ) (L u : ℝ)
    (x : Fin n → Fin m) :
    u ≤ reverseClockMax l r w L x ↔ ∃ i : Fin (r - l + 1),
      u ≤ ((l : ℝ) / ((r - i.val : ℕ) : ℝ)) * clockWeightedPrefix w x (r - i.val) + L := by
  rw [reverseClockMax, Finset.le_sup'_iff]
  simp

/-- The finite layer-cake consequence of the reverse all-height first-hit inequality. -/
theorem reverseClockMax_pos_mean_le {n m l r : ℕ} (hl : 0 < l) (hlr : l ≤ r) (hrm : r ≤ m)
    (w : Fin n → ℝ) (L : ℝ) {d : ℝ} (hd : 0 < d) :
    finiteMean (fun x : Fin n → Fin m => max 0 (reverseClockMax l r w L x)) ≤
      finiteMean (fun x : Fin n → Fin m => (max 0 (clockWeightedPrefix w x l + L + d)) ^ 2) /
        (2 * d) := by
  letI : Nonempty (Fin n → Fin m) := ⟨fun _ => ⟨0, hl.trans_le (hlr.trans hrm)⟩⟩
  apply finiteMean_pos_le_hinge_sq_of_tail (reverseClockMax l r w L)
    (fun x => clockWeightedPrefix w x l + L + d) hd
  intro u _
  have he : (fun x : Fin n → Fin m => u ≤ reverseClockMax l r w L x) =
      (fun x => ∃ i : Fin (r - l + 1),
        u ≤ ((l : ℝ) / ((r - i.val : ℕ) : ℝ)) * clockWeightedPrefix w x (r - i.val) + L) :=
    funext (fun x => propext (le_reverseClockMax_iff w L u x))
  have hG : (fun x : Fin n → Fin m => max 0 (clockWeightedPrefix w x l + L + d - u)) =
      (fun x => max 0 (clockWeightedPrefix w x l + L - u + d)) := by
    funext x
    exact congrArg (max (0 : ℝ)) (by ring)
  simpa only [he, hG] using reverse_hinge_tail hl hlr hrm w L u d

/-- Unnormalized prefix maximum with the same deterministic shift and aligned cutoffs. -/
def ordinaryClockMax {n m : ℕ} (l r : ℕ) (w : Fin n → ℝ) (L : ℝ) (x : Fin n → Fin m) : ℝ :=
  Finset.univ.sup' (clockWindow_nonempty l r) (fun i => clockWeightedPrefix w x (r - i.val) + L)

/-- Every aligned cutoff in the window is covered by the ordinary maximum. -/
theorem clockWeightedPrefix_add_le_ordinaryClockMax {n m l r s : ℕ} (hls : l ≤ s) (hsr : s ≤ r)
    (w : Fin n → ℝ) (L : ℝ) (x : Fin n → Fin m) :
    clockWeightedPrefix w x s + L ≤ ordinaryClockMax l r w L x := by
  let i : Fin (r - l + 1) := ⟨r - s, by omega⟩
  have hi : r - i.val = s := by dsimp [i]; omega
  have h := Finset.le_sup' (s := Finset.univ) (fun j : Fin (r - l + 1) =>
    clockWeightedPrefix w x (r - j.val) + L) (Finset.mem_univ i)
  simpa only [hi, ordinaryClockMax] using h

/-- For a nonnegative shift, compare the ordinary and reverse maxima pathwise.
No stopping-time claim about the ordinary cut is needed. -/
theorem ordinaryClockMax_pos_le {n m l r : ℕ} (hl : 0 < l) (hlr : l ≤ r)
    (w : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) (x : Fin n → Fin m) :
    max 0 (ordinaryClockMax l r w L x) ≤ (r : ℝ) / (l : ℝ) * max 0 (reverseClockMax l r w L x) := by
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  apply max_le
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hlR.le) (le_max_left _ _)
  · unfold ordinaryClockMax
    apply Finset.sup'_le
    intro i _
    let t := r - i.val
    change clockWeightedPrefix w x t + L ≤ _
    have hlt : l ≤ t := by have := i.isLt; dsimp [t]; omega
    have htR : 0 < (t : ℝ) := by exact_mod_cast hl.trans_le hlt
    have hltR : (l : ℝ) ≤ (t : ℝ) := by exact_mod_cast hlt
    have htrR : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r i.val
    have hscale : (t : ℝ) / (l : ℝ) * ((l : ℝ) / (t : ℝ)) = 1 := by
      rw [div_mul_div_comm, mul_comm (t : ℝ) (l : ℝ), div_self (mul_ne_zero hlR.ne' htR.ne')]
    have hJ : ((l : ℝ) / (t : ℝ)) * clockWeightedPrefix w x t + L ≤ reverseClockMax l r w L x :=
      (le_reverseClockMax_iff w L _ x).mpr ⟨i, le_rfl⟩
    calc
      _ ≤ clockWeightedPrefix w x t + ((t : ℝ) / (l : ℝ)) * L :=
        add_le_add_left (le_mul_of_one_le_left hL ((one_le_div₀ hlR).mpr hltR)) _
      _ = ((t : ℝ) / (l : ℝ)) * (((l : ℝ) / (t : ℝ)) * clockWeightedPrefix w x t + L) := by
        rw [mul_add, ← mul_assoc, hscale, one_mul]
      _ ≤ ((t : ℝ) / (l : ℝ)) * max 0 (reverseClockMax l r w L x) :=
        mul_le_mul_of_nonneg_left (hJ.trans (le_max_right _ _)) (div_nonneg htR.le hlR.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htrR hlR.le) (le_max_left _ _)

/-- The shifted ordinary maximum pays the window ratio once, outside the terminal bill. -/
theorem ordinaryClockMax_pos_mean_le {n m l r : ℕ} (hl : 0 < l) (hlr : l ≤ r) (hrm : r ≤ m)
    (w : Fin n → ℝ) {L d : ℝ} (hL : 0 ≤ L) (hd : 0 < d) :
    finiteMean (fun x : Fin n → Fin m => max 0 (ordinaryClockMax l r w L x)) ≤
      ((r : ℝ) / (l : ℝ)) *
        (finiteMean (fun x : Fin n → Fin m => (max 0 (clockWeightedPrefix w x l + L + d)) ^ 2) /
          (2 * d)) := by
  let k := (r : ℝ) / (l : ℝ)
  have hk : 0 ≤ k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ finiteMean (fun x : Fin n → Fin m => k * max 0 (reverseClockMax l r w L x)) := by
      unfold finiteMean
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun x _ => ordinaryClockMax_pos_le hl hlr w hL x)) (Nat.cast_nonneg _)
    _ = k * finiteMean (fun x : Fin n → Fin m => max 0 (reverseClockMax l r w L x)) := by
      unfold finiteMean
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reverseClockMax_pos_mean_le hl hlr hrm w L hd) hk

end

end BFAbsolute.Rank78
