import BFAbsolute.Head.DosaSgallTrace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real

/-! Rationalize a fixed Best Fit trace and a feasible offline packing simultaneously.
The additive comparison map fixes capacity one and preserves exact equalities. -/

namespace BFAbsolute.DosaSgall

open BFShared Module

private theorem exists_ratLinear_positive (tests : List ℝ) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ tests, 0 < x → 0 < g x := by
  let b := Module.Free.chooseBasis ℚ ℝ
  let C (v : Module.Free.ChooseBasisIndex ℚ ℝ → ℝ) (x : ℝ) : ℝ := b.constr ℚ v x
  have hcontinuous (x : ℝ) : Continuous (fun v => C v x) := by
    simp only [C, Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hself (x : ℝ) : C b x = x := by
    exact congrArg (fun L : ℝ →ₗ[ℚ] ℝ => L x)
      (b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ))
  let U (zs : List ℝ) : Set (Module.Free.ChooseBasisIndex ℚ ℝ → ℝ) :=
    { v | ∀ x ∈ zs, 0 < x → 0 < C v x }
  have hU : IsOpen (U tests) := by
    induction tests with
    | nil => simp [U]
    | cons x xs ih =>
      by_cases hx : 0 < x
      · have he : U (x :: xs) = { v | 0 < C v x } ∩ U xs := by
          ext v
          simp [U, hx]
        rw [he]
        exact (isOpen_lt continuous_const (hcontinuous x)).inter ih
      · have he : U (x :: xs) = U xs := by
          ext v
          simp [U, hx]
        rwa [he]
  have hne : (U tests).Nonempty := ⟨b, fun x _ hx => (hself x).symm ▸ hx⟩
  have hd : DenseRange (fun q : Module.Free.ChooseBasisIndex ℚ ℝ → ℚ =>
      fun i => (q i : ℝ)) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hd.exists_mem_open hU hne
  refine ⟨b.constr ℚ q, fun x hx hp => ?_⟩
  have he : ((b.constr ℚ q x : ℚ) : ℝ) = C (fun i => (q i : ℝ)) x := by
    simp [C, Basis.constr_apply, Finsupp.sum, Rat.smul_def]
  exact_mod_cast (show (0 : ℝ) < ((b.constr ℚ q x : ℚ) : ℝ) by rw [he]; exact hq x hx hp)

/-- Find a rational-valued additive map fixing one and realizing all the
original signs, including zeros, of finitely many tests. It is not asserted
to be monotone on all reals. -/
theorem exists_ratMap_preservesSigns (tests : List ℝ) :
    ∃ f : ℝ →+ ℝ, f 1 = 1 ∧ PreservesSigns f tests ∧ ∀ x, ∃ q : ℚ, f x = q := by
  obtain ⟨g, hg⟩ := exists_ratLinear_positive (1 :: tests ++ tests.map Neg.neg)
  have h1q : 0 < g 1 := hg 1 (by simp) zero_lt_one
  have h1 : (0 : ℝ) < (g 1 : ℝ) := by exact_mod_cast h1q
  let f : ℝ →+ ℝ :=
    { toFun := fun x => (g x : ℝ) / (g 1 : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by simp [add_div] }
  have hf (x : ℝ) : f x = (g x : ℝ) / (g 1 : ℝ) := rfl
  refine ⟨f, by rw [hf, div_self h1.ne'], ?_, fun x => ⟨g x / g 1, by simp [hf, Rat.cast_div]⟩⟩
  intro x hx
  have hpos (h : 0 < x) : 0 < f x := by
    have hq := hg x (by simp [hx]) h
    rw [hf]
    exact div_pos (by exact_mod_cast hq) h1
  have hneg (h : x < 0) : f x < 0 := by
    have hq := hg (-x) (by simp [List.mem_map.mpr ⟨x, hx, rfl⟩]) (neg_pos.mpr h)
    have hr : (0 : ℝ) < (g (-x) : ℝ) := by exact_mod_cast hq
    have hn : 0 < f (-x) := by rw [hf]; exact div_pos hr h1
    simpa using hn
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [(hneg h).not_ge, h.not_ge, (hneg h).le, h.le]
  · simp
  · simp [(hpos h).not_ge, h.not_ge, (hpos h).le, h.le]

private theorem rowLoad_mapSizes (I : Instance) (f : ℝ →+ ℝ)
    (hp : ∀ j, 0 < f (I.size j)) (hc : ∀ j, f (I.size j) ≤ 1)
    {b : ℕ} (p : Label I → Fin b) (j : Fin b) :
    rowLoad (mapSizes I f hp hc) p j = f (rowLoad I p j) := by
  simp only [rowLoad, map_sum, mapSizes]

/-- For each real instance and fixed labelled order, a rational-valued size
map preserves the entire BF trace and keeps an optimal assignment feasible. -/
theorem rational_trace_transfer (I : Instance) (π : Order I) :
    ∃ (f : ℝ →+ ℝ) (hp : ∀ a, 0 < f (I.size a)) (hc : ∀ a, f (I.size a) ≤ 1),
      (∀ a, ∃ q : ℚ, (mapSizes I f hp hc).size a = q) ∧
      (∀ j, destAt (mapSizes I f hp hc) π j = destAt I π j) ∧
      bins (mapSizes I f hp hc) π = bins I π ∧ opt (mapSizes I f hp hc) ≤ opt I := by
  classical
  obtain ⟨p, hp⟩ := (opt_spec I).2.1
  let T := traceTests I π ++ List.ofFn I.size ++ List.ofFn (fun a => 1 - I.size a) ++
    List.ofFn (fun j => 1 - rowLoad I p j)
  obtain ⟨f, hf, hs, hrat⟩ := exists_ratMap_preservesSigns T
  have htrace : PreservesSigns f (traceTests I π) := fun z hz => hs z (by simp [T, hz])
  have hpos (a : Label I) : 0 < f (I.size a) := by
    have hm : I.size a ∈ List.ofFn I.size := List.mem_ofFn.mpr ⟨a, rfl⟩
    exact lt_of_not_ge (fun h => (I.size_pos a).not_ge ((hs _ (by simp [T, hm])).2.mp h))
  have hcap (a : Label I) : f (I.size a) ≤ 1 := by
    have hm : 1 - I.size a ∈ List.ofFn (fun j => 1 - I.size j) := List.mem_ofFn.mpr ⟨a, rfl⟩
    have h := ((hs _ (by simp [T, hm])).1).mpr (sub_nonneg.mpr (I.size_le_one a))
    simpa only [map_sub, hf, sub_nonneg] using h
  refine ⟨f, hpos, hcap, fun a => hrat (I.size a),
    destAt_mapSizes I π f hf hpos hcap htrace, bins_mapSizes I π f hf hpos hcap htrace, ?_⟩
  apply (opt_spec _).2.2 _
  refine ⟨p, fun j => ?_⟩
  rw [rowLoad_mapSizes]
  have hm : 1 - rowLoad I p j ∈ List.ofFn (fun k => 1 - rowLoad I p k) :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have h := ((hs _ (by simp [T, hm])).1).mpr (sub_nonneg.mpr (hp j))
  simpa only [map_sub, hf, sub_nonneg] using h

/-- The exact labelled cap reduces to the rational-size case, with no
additional hypothesis about the real trace or the offline optimum. -/
theorem cap_of_rational
    (h : ∀ (I : Instance), (∀ a, ∃ q : ℚ, I.size a = q) →
      ∀ π : Order I, bins I π ≤ (17 * opt I) / 10) (I : Instance) (π : Order I) :
    bins I π ≤ (17 * opt I) / 10 := by
  obtain ⟨f, hp, hc, hrat, _, hb, ho⟩ := rational_trace_transfer I π
  rw [← hb]
  exact (h _ hrat π).trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 ho))

end BFAbsolute.DosaSgall
