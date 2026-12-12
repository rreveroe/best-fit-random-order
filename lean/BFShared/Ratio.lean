import BFShared.Mean
import BFShared.Pair
import BFShared.State
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.LiminfLimsup

namespace BFShared

noncomputable section

private theorem length_lt_two_sum_add_one : ∀ (s : State), s ≠ [] →
    (∀ a ∈ s, 0 < a) → s.Pairwise (fun a b => 1 < a + b) →
    (s.length : ℝ) < s.sum + s.sum + 1
  | [], hn, _, _ => (hn rfl).elim
  | [a], _, h, _ => by
    have ha := h a (by simp)
    simpa using add_lt_add_right (add_pos ha ha) (1 : ℝ)
  | a :: b :: s, _, hpos, hpair => by
    have hab : 1 < a + b := (List.pairwise_cons.mp hpair).1 b (by simp)
    have ht : (s.length : ℝ) ≤ s.sum + s.sum + 1 := by
      by_cases hn : s = []
      · simp [hn]
      · exact (length_lt_two_sum_add_one s hn (fun y hy => hpos y (by simp [hy]))
          (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2).le
    calc
      ((a :: b :: s).length : ℝ) = (1 + 1) + (s.length : ℝ) := by
        simp [add_left_comm, add_comm, one_add_one_eq_two]
      _ < ((a + b) + (a + b)) + (s.sum + s.sum + 1) := add_lt_add_of_lt_of_le (add_lt_add hab hab) ht
      _ = (a :: b :: s).sum + (a :: b :: s).sum + 1 := by
        simp [add_assoc, add_left_comm, add_comm]

theorem final_sum_eq_volume (I : Instance) (π : Order I) :
    (stateAfter I π I.n).sum = volume I := by
  rw [(prefix_invariant I π I.n).2]
  have ht : (word I π).take I.n = word I π := by simp [word]
  rw [ht]
  simp only [word, List.map_ofFn, List.sum_ofFn, volume]
  exact Equiv.sum_comp π I.size

/-- Coarse pointwise bound using disjoint consecutive pairs of opened bins. -/
theorem bins_le_twice_opt (I : Instance) (π : Order I) : bins I π ≤ 2 * opt I := by
  let s := stateAfter I π I.n
  change s.length ≤ 2 * opt I
  by_cases hn : s = []
  · simp [hn]
  have hs : s.Pairwise (fun a b => 1 < a + b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact pair_load_gt_one I π I.n le_rfl ⟨i, hi⟩ ⟨j, hj⟩ (by
      intro he
      exact (ne_of_lt hij) (congrArg Fin.val he))
  have h := length_lt_two_sum_add_one s hn (fun a ha => ((prefix_invariant I π I.n).1 a ha).1) hs
  have hv : s.sum ≤ (opt I : ℝ) := (final_sum_eq_volume I π).le.trans (volume_le_opt I)
  have hcast : (s.length : ℝ) < (opt I : ℝ) + (opt I : ℝ) + 1 :=
    h.trans_le (add_le_add_right (add_le_add hv hv) 1)
  have hn' : s.length < opt I + opt I + 1 := by exact_mod_cast hcast
  omega

/-- SH-COARSE. This does not assume an external deterministic bound. -/
theorem ratio_mem_Icc (I : Instance) : ratio I ∈ Set.Icc (0 : ℝ) 2 := by
  have hk : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
  have h0 : 0 ≤ expectedBins I := le_permMean I _ 0 (fun _ => Nat.cast_nonneg _)
  have h2 : expectedBins I ≤ 2 * (opt I : ℝ) := permMean_le I _ _ fun π => by
    exact_mod_cast bins_le_twice_opt I π
  exact ⟨div_nonneg h0 hk.le, (div_le_iff₀ hk).mpr h2⟩

def ratiosAt (k : ℕ) : Set ℝ := {r | ∃ I : Instance, opt I = k ∧ ratio I = r}

def Up (k : ℕ) : ℝ := if k = 0 then 0 else sSup (ratiosAt k)

def R : ℝ := sSup (Up '' {k : ℕ | 0 < k})

def rhoInf : ℝ := Filter.limsup Up (Filter.atTop : Filter ℕ)

private def unitInstance (k : ℕ) (hk : 0 < k) : Instance where
  n := k
  n_pos := hk
  size := fun _ => 1
  size_pos := fun _ => zero_lt_one
  size_le_one := fun _ => le_rfl

private theorem unitInstance_opt (k : ℕ) (hk : 0 < k) : opt (unitInstance k hk) = k := by
  let I := unitInstance k hk
  have hvol : volume I = (k : ℝ) := by simp [I, unitInstance, BFShared.Label, volume]
  have h := volume_le_opt I
  rw [hvol] at h
  refine le_antisymm ?_ (by exact_mod_cast h)
  exact (opt_spec I).2.2 k (feasible_singletons I)

/-- SH-FIBER. Nonemptiness is required even though zero is assigned a conventional `Up`. -/
theorem ratiosAt_nonempty_bddAbove {k : ℕ} (hk : 0 < k) :
    (ratiosAt k).Nonempty ∧ BddAbove (ratiosAt k) := by
  refine ⟨⟨ratio (unitInstance k hk), unitInstance k hk, unitInstance_opt k hk, rfl⟩, ⟨2, ?_⟩⟩
  rintro r ⟨I, _, rfl⟩
  exact (ratio_mem_Icc I).2

/-- SH-UP-MEM. -/
theorem ratio_le_up (I : Instance) : ratio I ≤ Up (opt I) := by
  have hk := (opt_spec I).1
  rw [Up, if_neg hk.ne']
  exact le_csSup (ratiosAt_nonempty_bddAbove hk).2 ⟨I, rfl, rfl⟩

/-- SH-UP-LE. -/
theorem up_le {k : ℕ} {c : ℝ} (hk : 0 < k)
    (h : ∀ I : Instance, opt I = k → ratio I ≤ c) : Up k ≤ c := by
  rw [Up, if_neg hk.ne']
  apply csSup_le (ratiosAt_nonempty_bddAbove hk).1
  rintro r ⟨I, hI, rfl⟩
  exact h I hI

theorem up_mem_Icc (k : ℕ) : Up k ∈ Set.Icc (0 : ℝ) 2 := by
  by_cases h : k = 0
  · simp [Up, h]
  have hk : 0 < k := Nat.pos_of_ne_zero h
  have hI := unitInstance_opt k hk
  have hl := (ratio_mem_Icc (unitInstance k hk)).1.trans (ratio_le_up (unitInstance k hk))
  rw [hI] at hl
  exact ⟨hl, up_le hk fun I _ => (ratio_mem_Icc I).2⟩

theorem upPositive_nonempty_bddAbove :
    (Up '' {k : ℕ | 0 < k}).Nonempty ∧ BddAbove (Up '' {k : ℕ | 0 < k}) := by
  refine ⟨⟨Up 1, 1, Nat.one_pos, rfl⟩, ⟨2, ?_⟩⟩
  rintro r ⟨k, _, rfl⟩
  exact (up_mem_Icc k).2

/-- SH-R-LE. No monotonicity of the sequence of fixed-optimum bounds is used. -/
theorem R_le {c : ℝ} (h : ∀ k : ℕ, 0 < k → Up k ≤ c) : R ≤ c := by
  apply csSup_le upPositive_nonempty_bddAbove.1
  rintro r ⟨k, hk, rfl⟩
  exact h k hk

end

end BFShared
