import BFAsymptotic.ThresholdWarmCalendar

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section
namespace BandCalendar
variable {m u : ℕ} (D : BandCalendar m u)

/-- The original physical word, before and after restoring the gaps.
Lengths of the restored gaps do not enter the warm interference count. -/
def expanded (size : Fin m → ℝ) (w : Fin m → Fin m) : ℕ → List ℝ
  | 0 => []
  | k+1 => if hk : k < m+u then
      expanded size w k ++ D.gaps ⟨k,hk⟩ ++ [D.physicalItem size w ⟨k,hk⟩]
    else expanded size w k

theorem physical_eq_expanded (initial : State) (size : Fin m → ℝ) (w : Fin m → Fin m) (k : ℕ) :
    D.physicalBeforeGap initial size w k = runFrom initial (D.expanded size w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < m+u
    · simp only [physicalBeforeGap,expanded,dif_pos hk,ih,runFrom_append]
      rfl
    · simp only [physicalBeforeGap,expanded,dif_neg hk,ih]

private theorem expanded_prefix (size : Fin m → ℝ) (w : Fin m → Fin m) {k l : ℕ} (hk : k ≤ l) :
    D.expanded size w k <+: D.expanded size w l := by
  induction l with
  | zero =>
    have he : k = 0 := by omega
    rw [he]
  | succ l ih =>
    by_cases he : k=l+1
    · exact he ▸ List.prefix_refl _
    · apply List.IsPrefix.trans (ih (by omega))
      by_cases hh : l < m+u
      · simp only [expanded,dif_pos hh]
        exact (List.prefix_append ..).trans (List.prefix_append ..)
      · simp only [expanded,dif_neg hh,List.prefix_refl]

private theorem gap_shield_from_clock (s rest : State) (xs pre gap tail : List ℝ) (u w : ℝ)
    (hxs : xs = pre++gap++tail) (hr : rest = runFrom s pre)
    (hx : ∀ x ∈ xs, 0 < x) (hg : ∀ x ∈ gap, x ≤ u)
    (p : Fin s.length) (hp : u ≤ 1-s.get p ∧ 1-s.get p ≤ w)
    (hsurv : ∀ i : Fin xs.length, blockDest s xs i ≠ p.val) : ShieldedGap w rest gap := by
  induction gap generalizing rest pre with
  | nil => exact .nil _
  | cons x gap ih =>
    have hxe : xs = pre ++ x :: (gap++tail) := by simpa only [List.append_assoc,List.cons_append] using hxs
    have hhead : x ∈ xs := by rw [hxe]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hpre : blockFrame s xs pre.length = rest := by rw [blockFrame,hxe,List.take_left,hr]
    have hR := reach_run s pre (fun y hy => (hx y (by rw [hxe]; exact List.mem_append_left _ hy)).le)
    have hl : s.length ≤ rest.length := by rw [hr]; exact (warm_reach_extends hR).1
    let p' := p.castLE hl
    have hlen : pre.length ≤ xs.length := by rw [hxe]; simp
    have hf := survivor_load s xs p pre.length hlen hsurv
    rw [hpre] at hf
    have hi : p.val < rest.length := p'.isLt
    have hEq : rest.get p' = s.get p := by
      simpa only [loadAt,List.getElem?_eq_getElem hi,Option.getD_some,List.get_eq_getElem] using hf
    have hW : ∃ j, target rest x = some j ∧ 1-rest.get j ≤ w :=
      shield_step rest x w p' (by rw [hEq]; have h := hg x (by simp); linarith only [h,hp.1]) (by rw [hEq]; exact hp.2)
    apply ShieldedGap.cons rest x gap (hx x hhead).le hW
    apply ih (step rest x) (pre++[x])
    · simpa only [List.append_assoc,List.singleton_append] using hxe
    · simp only [hr,runFrom_append]
      rfl
    · exact fun a ha => hg a (List.mem_cons_of_mem _ ha)

/-- A surviving head witness yields every required gap certificate of
the fixed calendar. The certificate is not part of `policy`. -/
theorem high_calendar_shield (initial : State) (size : Fin m → ℝ) (w : Fin m → Fin m) (tail : List ℝ)
    (u0 w0 : ℝ) (p : Fin initial.length) (hp : u0 ≤ 1-initial.get p ∧ 1-initial.get p ≤ w0)
    (hx : ∀ x ∈ D.expanded size w (m+u) ++ tail, 0 < x)
    (hg : ∀ k : Fin (m+u), ∀ x ∈ D.gaps k, x ≤ u0) (htail : ∀ x ∈ tail, x ≤ u0)
    (hsurv : ∀ i : Fin (D.expanded size w (m+u) ++ tail).length,
      blockDest initial (D.expanded size w (m+u) ++ tail) i ≠ p.val) :
    (∀ k : Fin (m+u), ShieldedGap w0 (D.physicalBeforeGap initial size w k.val) (D.gaps k)) ∧
    ShieldedGap w0 (D.physicalBeforeGap initial size w (m+u)) tail := by
  constructor
  · intro k
    have he := D.expanded_prefix size w (Nat.succ_le_of_lt k.isLt)
    obtain ⟨rest,hrest⟩ := he
    have h' : D.expanded size w (m+u) ++ tail =
        D.expanded size w k.val ++ D.gaps k ++ ([D.physicalItem size w k] ++ rest ++ tail) := by
      rw [← hrest,expanded]
      simp only [dif_pos k.isLt,List.append_assoc]
    exact gap_shield_from_clock initial _ _ _ _ _ _ _ h' (D.physical_eq_expanded ..) hx (hg k) p hp hsurv
  · apply gap_shield_from_clock initial _ (D.expanded size w (m+u) ++ tail) (D.expanded size w (m+u)) tail [] u0 w0
    · simp only [List.append_nil]
    · exact D.physical_eq_expanded ..
    · exact hx
    · exact htail
    · exact hp
    · exact hsurv

/-- Apply U1 after the kept slots are identified. All erased gaps and
trailing letters are proved harmless from the pathwise survivor;
none of them enlarges u, the number of middle-band coordinates. -/
theorem expanded_high_warm_mean (J : Instance) (D : BandCalendar J.n u) (s : State) (lo hi : ℝ) (tail : List ℝ)
    (hI : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) (hsize : ∀ a, hi < J.size a)
    (hband : ∀ i, 0 < D.band i ∧ D.band i ≤ 1)
    (hgap : ∀ k : Fin (J.n+u), ∀ x ∈ D.gaps k, x ≤ lo) (htail : ∀ x ∈ tail, x ≤ lo)
    (hx : ∀ π : Order J, ∀ x ∈ D.expanded J.size π (J.n+u)++tail, 0 < x)
    (survives : ∀ π : Order J, ∃ p : Fin s.length, (lo ≤ 1-s.get p ∧ 1-s.get p ≤ hi) ∧
      ∀ i : Fin (D.expanded J.size π (J.n+u)++tail).length,
        blockDest s (D.expanded J.size π (J.n+u)++tail) i ≠ p.val) :
    permMean J (fun π => (((runFrom s (D.expanded J.size π (J.n+u)++tail)).length-s.length:ℕ):ℝ)) ≤
      (13/10:ℝ)*restrictedCost J Finset.univ+2*(u:ℝ)+272*(1+(J.n:ℝ)^(7/8:ℝ)) := by
  have h (π : Order J) :
      (∀ k : Fin (J.n+u), ShieldedGap hi (D.physicalBeforeGap s J.size π k.val) (D.gaps k)) ∧
      ShieldedGap hi (D.physicalBeforeGap s J.size π (J.n+u)) tail := by
    obtain ⟨p,hp,hp'⟩ := survives π
    exact D.high_calendar_shield s J.size π tail lo hi p hp (hx π) hgap htail hp'
  have h0 := D.high_warm_mean J s hi hI hsize hband (fun π => (h π).1)
  refine le_trans (le_of_eq (congrArg (permMean J) (funext (fun π => ?_)))) h0
  have ht := erase_gap (h π).2 _ (wide_same hi (D.physicalBeforeGap s J.size π (J.n+u)))
  have ht' := ht.length_eq
  rw [D.physical_eq_expanded s J.size π (J.n+u)] at ht'
  rw [runFrom_append,D.physical_eq_expanded s J.size π (J.n+u),ht']

end BandCalendar
end
end BFAsymptotic
