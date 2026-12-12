import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace BFAbsolute.Head

open scoped BigOperators

/-- A support-function test for the convex hull of a nonempty finite set of real rows.
The separator is obtained from a minimizer of squared Euclidean distance. -/
theorem mem_convexHull_of_row_support {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : S.Finite) (hne : S.Nonempty) {x : ι → ℝ}
    (hs : ∀ c : ι → ℝ, ∃ v ∈ S, (∑ i, c i * x i) ≤ ∑ i, c i * v i) :
    x ∈ convexHull ℝ S := by
  classical
  let K := convexHull ℝ S
  let F : (ι → ℝ) → ℝ := fun u => ∑ i, (x i - u i)^2
  have hF : Continuous F := by
    unfold F
    fun_prop
  obtain ⟨u, hu, hmin⟩ := hS.isCompact_convexHull.exists_isMinOn
    (hne.mono (subset_convexHull ℝ S)) hF.continuousOn
  by_contra hx
  let c : ι → ℝ := fun i => x i - u i
  obtain ⟨v, hv, hsupport⟩ := hs c
  let D := ∑ i, c i * (v i - u i)
  let Q := ∑ i, (v i - u i)^2
  have hFpos : 0 < F u := by
    have hxu : x ≠ u := fun h => hx (h ▸ hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxu
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j - u j)) (Finset.mem_univ i))
  have hDF : F u ≤ D := by
    unfold D F
    rw [show (∑ i, (x i - u i)^2) = ∑ i, (c i * x i - c i * u i) by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [c]
      ring]
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_le_sub_right hsupport _
  have hD : 0 < D := hFpos.trans_le hDF
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  let t := D / (D + Q + 1)
  have hden : 0 < D + Q + 1 := by linarith
  have ht : 0 < t := div_pos hD hden
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have htQ : t * Q ≤ D := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  let w : ι → ℝ := (1 - t) • u + t • v
  have hw : w ∈ K := (convex_convexHull ℝ S) hu (subset_convexHull ℝ S hv)
    (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t)
  have hFw : F w = F u - 2 * t * D + t^2 * Q := by
    unfold F D Q
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    ring
  have hbetter : F w < F u := by
    rw [hFw]
    have hprod := mul_le_mul_of_nonneg_left htQ ht.le
    have hpos := mul_pos ht hD
    nlinarith only [hprod, hpos]
  exact (not_lt_of_ge (hmin hw)) hbetter

/-- The row with three specified labels and with zero at every other label. -/
def threeEntryRow {ι : Type*} [DecidableEq ι] (ip ia ib : ι) (p a b : ℝ) (i : ι) : ℝ :=
  (if i = ip then p else 0) + (if i = ia then a else 0) + (if i = ib then b else 0)

private theorem sum_mul_threeEntryRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (ip ia ib : ι) (p a b : ℝ) :
    (∑ i, c i * threeEntryRow ip ia ib p a b i) = c ip * p + c ia * a + c ib * b := by
  classical
  simp [threeEntryRow, mul_add, Finset.sum_add_distrib, mul_ite]

private theorem exists_perm_three {ι : Type*} [DecidableEq ι]
    {i j k ip ia ib : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpa : ip ≠ ia) (hpb : ip ≠ ib) (hab : ia ≠ ib) :
    ∃ σ : Equiv.Perm ι, σ i = ip ∧ σ j = ia ∧ σ k = ib := by
  let e := Equiv.swap i ip
  have hei : e i = ip := Equiv.swap_apply_left _ _
  have hej : e j ≠ ip := fun h => hij (e.injective (hei.trans h.symm))
  let f := e.trans (Equiv.swap (e j) ia)
  have hfi : f i = ip := by
    change Equiv.swap (e j) ia (e i) = ip
    rw [hei, Equiv.swap_apply_of_ne_of_ne hej.symm hpa]
  have hfj : f j = ia := Equiv.swap_apply_left _ _
  have hfki : f k ≠ ip := fun h => hik (f.injective (hfi.trans h.symm))
  have hfkj : f k ≠ ia := fun h => hjk (f.injective (hfj.trans h.symm))
  refine ⟨f.trans (Equiv.swap (f k) ib), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (f k) ib (f i) = ip
    rw [hfi, Equiv.swap_apply_of_ne_of_ne hfki.symm hpb]
  · change Equiv.swap (f k) ib (f j) = ia
    rw [hfj, Equiv.swap_apply_of_ne_of_ne hfkj.symm hab]

/-- Special HLP comparison in support-function form. The witnessing arrangement
places `a` at a minimum weight, `b` at a second minimum, and `p` at a maximum
weight, with ties resolved by using distinct labels. -/
theorem threeEntryRow_orbit_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} {ip ia ib : ι}
    (hpa : ip ≠ ia) (hpb : ip ≠ ib) (hab : ia ≠ ib) {p a b : ℝ}
    (htotal : (∑ i, x i) = p + a + b) (hlower : ∀ i, a ≤ x i)
    (hpos : (∑ i, max (x i) 0) ≤ p) (c : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, (∑ i, c i * x i) ≤
      ∑ i, c i * (threeEntryRow ip ia ib p a b ∘ σ) i := by
  classical
  have hn : 3 ≤ Fintype.card ι := by
    have hh : ({ip, ia, ib} : Finset ι).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [hpa, hpb, hab] using hh
  obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image Finset.univ c ⟨ia, Finset.mem_univ _⟩
  let U := (Finset.univ : Finset ι).erase j
  have hU : U.card = Fintype.card ι - 1 := by
    simp [U, Finset.card_erase_of_mem]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image U c hUne
  let V := U.erase k
  have hV : V.card = U.card - 1 := Finset.card_erase_of_mem hk
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image V c hVne
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have hiU : i ∈ U := (Finset.mem_erase.mp hi).2
  have hij : i ≠ j := (Finset.mem_erase.mp hiU).1
  have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hki : c k ≤ c i := hkmin _ hiU
  have hnonneg : ∀ l, 0 ≤ c l - c k ∨ l = j := by
    intro l
    by_cases h : l = j
    · exact Or.inr h
    · exact Or.inl (sub_nonneg.mpr (hkmin _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)))
  have hmax : ∀ l, c l ≤ c i := by
    intro l
    rcases eq_or_ne l j with rfl | hlj
    · exact hjmin _ (Finset.mem_univ _)
    rcases eq_or_ne l k with rfl | hlk
    · exact hki
    · exact himax _ (by simp [V, U, hlj, hlk])
  have hbound : ∀ l, (c l - c k) * x l ≤
      (c i - c k) * max (x l) 0 + (if l = j then (c j - c k) * a else 0) := by
    intro l
    by_cases h : l = j
    · subst l
      rw [if_pos rfl]
      exact (mul_le_mul_of_nonpos_left (hlower j) (sub_nonpos.mpr (hjmin _ (Finset.mem_univ _)))).trans
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hki) (le_max_right _ _)))
    · rw [if_neg h, add_zero]
      have hl := (hnonneg l).resolve_right h
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hl).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right (hmax l) _) (le_max_right _ _))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun l _ => hbound l
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, htotal] at hh
  have hp := mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hki)
  obtain ⟨σ, hσi, hσj, hσk⟩ := exists_perm_three hij hik hjk hpa hpb hab
  refine ⟨σ, ?_⟩
  have hrow : threeEntryRow ip ia ib p a b ∘ σ = threeEntryRow i j k p a b := by
    funext l
    have heqi : σ l = ip ↔ l = i := by rw [← hσi, σ.apply_eq_iff_eq]
    have heqj : σ l = ia ↔ l = j := by rw [← hσj, σ.apply_eq_iff_eq]
    have heqk : σ l = ib ↔ l = k := by rw [← hσk, σ.apply_eq_iff_eq]
    simp [threeEntryRow, heqi, heqj, heqk]
  rw [hrow, sum_mul_threeEntryRow]
  nlinarith only [hh, hp]

/-- A row with total `p + a + b`, floor `a`, and positive part at most `p`
belongs to the actual convex hull of the labelled permutation orbit of the
three-entry row. In particular this applies when `p > 0` and `a ≤ b ≤ 0`. -/
theorem mem_orbitHull_threeEntryRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} {ip ia ib : ι}
    (hpa : ip ≠ ia) (hpb : ip ≠ ib) (hab : ia ≠ ib) {p a b : ℝ}
    (htotal : (∑ i, x i) = p + a + b) (hlower : ∀ i, a ≤ x i)
    (hpos : (∑ i, max (x i) 0) ≤ p) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι =>
      threeEntryRow ip ia ib p a b ∘ σ) := by
  apply mem_convexHull_of_row_support (Set.finite_range _) (Set.range_nonempty _)
  intro c
  obtain ⟨σ, hσ⟩ := threeEntryRow_orbit_support hpa hpb hab htotal hlower hpos c
  exact ⟨_, ⟨σ, rfl⟩, hσ⟩

/-- The same hull comparison for an arbitrary named row whose entries are
specified pointwise, with its total premise expressed as equality of row totals. -/
theorem mem_orbitHull_of_three_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} {ip ia ib : ι} (hpa : ip ≠ ia) (hpb : ip ≠ ib) (hab : ia ≠ ib)
    {p a b : ℝ} (hyp : y ip = p) (hya : y ia = a) (hyb : y ib = b)
    (hy0 : ∀ i, i ≠ ip → i ≠ ia → i ≠ ib → y i = 0)
    (htotal : (∑ i, x i) = ∑ i, y i) (hlower : ∀ i, a ≤ x i)
    (hpos : (∑ i, max (x i) 0) ≤ p) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι => y ∘ σ) := by
  have hy : y = threeEntryRow ip ia ib p a b := by
    funext i
    rcases eq_or_ne i ip with rfl | h₁
    · simp [threeEntryRow, hpa, hpb, hyp]
    rcases eq_or_ne i ia with rfl | h₂
    · simp [threeEntryRow, hpa.symm, hab, hya]
    rcases eq_or_ne i ib with rfl | h₃
    · simp [threeEntryRow, hpb.symm, hab.symm, hyb]
    · simp [threeEntryRow, h₁, h₂, h₃, hy0 i h₁ h₂ h₃]
  subst y
  have hsum := sum_mul_threeEntryRow (fun _ => (1 : ℝ)) ip ia ib p a b
  simp only [one_mul] at hsum
  exact mem_orbitHull_threeEntryRow hpa hpb hab (htotal.trans hsum) hlower hpos

end BFAbsolute.Head
