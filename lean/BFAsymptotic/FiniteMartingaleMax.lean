import BFAsymptotic.WarmFiniteMax

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section
variable {Ω : Type*}

/-- Partial sums and their absolute running maximum, using deterministic
calendar positions. -/
def martPartial (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, d j ω

def martMax (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |martPartial d j.val ω|)

def notHit (d : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) : Prop :=
  ∀ k ≤ j, |martPartial d k ω| < a

def stoppedPartial (d : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range j, if notHit d a k ω then d k ω else 0

private theorem stop_step (d : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) :
    stoppedPartial d a (j+1) ω = stoppedPartial d a j ω + if notHit d a j ω then d j ω else 0 := by
  exact Finset.sum_range_succ _ _

private theorem stop_hit_ge (d : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (ω : Ω) (h : a ≤ martMax d n ω) :
    a ≤ |stoppedPartial d a n ω| := by
  have hhit : ∃ j, j ≤ n ∧ a ≤ |martPartial d j ω| := by
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (f := fun j : Fin (n+1) => |martPartial d j.val ω|) Finset.univ_nonempty
    exact ⟨j.val,Nat.le_of_lt_succ j.isLt,h.trans_eq hj⟩
  let j := Nat.find hhit
  obtain ⟨hj,hh⟩ := Nat.find_spec hhit
  have hstep (k : ℕ) (hk : k < j) : notHit d a k ω := by
    intro l hl
    by_contra! he
    exact (Nat.find_min hhit (hl.trans_lt hk)) ⟨hl.trans (hk.le.trans hj),he⟩
  have hs (k : ℕ) (hk : j ≤ k) : ¬ notHit d a k ω := fun he => not_lt_of_ge hh (he j hk)
  have he : stoppedPartial d a n ω = martPartial d j ω := by
    unfold stoppedPartial martPartial
    calc
      _ = ∑ k ∈ Finset.range j, if notHit d a k ω then d k ω else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_mono hj)
        intro k _ hk
        exact if_neg (hs _ (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))))
      _ = _ := Finset.sum_congr rfl (fun k hk => if_pos (hstep k (Finset.mem_range.mp hk)))
  rwa [he]

variable [Fintype Ω]

/-- Stopped-square bound from the predictable cross-term identity.  In
applications the test function built from past increments is measurable
on the fixed prefix fibers and the next increment has conditional mean
zero on each such fiber. No independence over time is required. -/
theorem stopped_partial_second (p : CycleLaw Ω) (d : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ)
    (hcross : ∀ j < n, p.average (fun ω => if notHit d a j ω then stoppedPartial d a j ω*d j ω else 0) = 0) :
    p.average (fun ω => (stoppedPartial d a n ω)^2) ≤ ∑ j ∈ Finset.range n, p.average (fun ω => (d j ω)^2) := by
  induction n with
  | zero => simp [stoppedPartial,CycleLaw.average_const]
  | succ n ih =>
    have he (ω : Ω) : (stoppedPartial d a (n+1) ω)^2 ≤ (stoppedPartial d a n ω)^2+
        2*(if notHit d a n ω then stoppedPartial d a n ω*d n ω else 0)+(d n ω)^2 := by
      rw [stop_step]
      by_cases h : notHit d a n ω
      · rw [if_pos h,if_pos h]; ring_nf; rfl
      · rw [if_neg h,if_neg h]; simp only [add_zero,mul_zero]; exact le_add_of_nonneg_right (sq_nonneg _)
    have h := finite_avg_mono p he
    simp only [finite_avg_add,finite_avg_scale,hcross n (Nat.lt_succ_self n),mul_zero,add_zero] at h
    rw [Finset.sum_range_succ]
    exact h.trans (add_le_add_right (ih (fun j hj => hcross j hj.step)) _)

/-- Finite absolute maximal estimate for genuine conditional-mean-zero
increments. The square budget is kept explicit for the bridge and for
block-reward martingales. -/
theorem mart_max_mean [Nonempty Ω] (p : CycleLaw Ω) (d : ℕ → Ω → ℝ) (n : ℕ)
    (hcross : ∀ a : ℝ, ∀ j < n, p.average (fun ω => if notHit d a j ω then stoppedPartial d a j ω*d j ω else 0) = 0) :
    p.average (martMax d n) ≤ 3*Real.sqrt (1+∑ j ∈ Finset.range n, p.average (fun ω => (d j ω)^2)) := by
  let V := ∑ j ∈ Finset.range n, p.average (fun ω => (d j ω)^2)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun j _ => by
    simpa only [CycleLaw.average_const] using finite_avg_mono p (f := fun _ => 0) (fun ω => sq_nonneg (d j ω)))
  have hn (ω : Ω) : 0 ≤ martMax d n ω :=
    (abs_nonneg (martPartial d 0 ω)).trans (Finset.le_sup' (fun j : Fin (n+1) => |martPartial d j.val ω|)
      (Finset.mem_univ (⟨0,Nat.succ_pos n⟩ : Fin (n+1))))
  apply mean_of_square_tail p (martMax d n) V hV hn
  intro a ha
  have h (ω : Ω) : a^2*CycleLaw.indicator (fun ω => a ≤ martMax d n ω) ω ≤ (stoppedPartial d a n ω)^2 := by
    by_cases he : a ≤ martMax d n ω
    · have hh : CycleLaw.indicator (fun ω => a ≤ martMax d n ω) ω = 1 := CycleLaw.indicator_yes he
      rw [hh,mul_one,← sq_abs (stoppedPartial d a n ω)]
      exact pow_le_pow_left₀ ha.le (stop_hit_ge d a n ω he) _
    · have hh : CycleLaw.indicator (fun ω => a ≤ martMax d n ω) ω = 0 := CycleLaw.indicator_no he
      rw [hh,mul_zero]
      exact sq_nonneg _
  have he := finite_avg_mono p h
  rw [finite_avg_scale] at he
  exact he.trans (stopped_partial_second p d n a (hcross a))

end
end BFAsymptotic
