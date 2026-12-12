import BFAsymptotic.EnvelopeRefinement

namespace BFAsymptotic

/-- High-inventory potential: mixed count plus inner triples plus the large
singleton indicator (counted if present). -/
def inventoryUnit : CoarseAtom → ℕ
  | .mixed | .triple _ | .single .outerLarge => 1
  | _ => 0

def inventory (s : List CoarseAtom) : ℕ := (s.map inventoryUnit).sum

private lemma inventory_append (u v : List CoarseAtom) : inventory (u++v) = inventory u+inventory v := by
  simp [inventory, List.sum_append]

private lemma coarsePrecedes_mixed_nonpriority (b : CoarseAtom) (hb : 1 < b.phase) :
    coarsePrecedes .mixed b := Or.inl hb

private lemma inner_phase_forced (j : Fin 4) (pre : List CoarseAtom) (b : CoarseAtom) (post : List CoarseAtom)
    (h : .mixed ∈ pre ++ b::post)
    (hp : ∀ c ∈ pre ++ b::post, alwaysFits (.inner j) c → ¬ coarsePrecedes c b) : b.phase ≤ 1 := by
  by_contra! hbad
  exact hp .mixed h trivial (coarsePrecedes_mixed_nonpriority b hbad)

/-- L3-E-DRIFT-INNER. While there is a mixed box, an inner arrival cannot
open or serve a pair/singleton. It seals an eligible N or a mixed box, so
this potential goes down by exactly one. -/
theorem inventory_inner_decrease (j : Fin 4) {s t : List CoarseAtom} {o : ℕ}
    (h : CoarseStep (.inner j) s t o) (hm : .mixed ∈ s) : inventory t + 1 = inventory s := by
  cases h with
  | openBin s hf => exact False.elim (hf .mixed hm trivial)
  | place pre b post out _ hp hu =>
    have hphase := inner_phase_forced j pre b post hm hp
    cases b with
    | mixed =>
      have he : out = none := by simpa [coarseAfter] using hu
      subst out; simp [inventory, inventoryUnit]; omega
    | triple z =>
      have he : out = none := by simpa [coarseAfter] using hu
      subst out; simp [inventory, inventoryUnit]; omega
    | innerPair a b => simp [CoarseAtom.phase] at hphase
    | outerPair => simp [CoarseAtom.phase] at hphase
    | single a => simp [CoarseAtom.phase] at hphase

private lemma outer_small_local (b : CoarseAtom) (out : Option CoarseAtom)
    (h : out ∈ coarseAfter b .outerSmall) : inventory out.toList ≤ inventoryUnit b := by
  cases b with
  | single a =>
    cases a with
    | inner j => have ho : out = some .outerPair := by simpa [coarseAfter] using h
                 subst out; simp [inventory,inventoryUnit]
    | outerSmall => have ho : out = some .outerPair := by simpa [coarseAfter] using h
                    subst out; decide
    | outerLarge =>
      rcases (show out = some .mixed ∨ out = none by simpa [coarseAfter] using h) with he | he <;> subst out <;> decide
  | _ => have ho : out = none := by simpa [coarseAfter] using h
         subst out; simp [inventory]

/-- L3-E-DRIFT-A. An outer small arrival never increases the potential. -/
theorem inventory_outer_small_nonincrease {s t : List CoarseAtom} {o : ℕ}
    (h : CoarseStep .outerSmall s t o) : inventory t ≤ inventory s := by
  cases h with
  | openBin s _ => simp [inventory,inventoryUnit]
  | place pre b post out _ _ hout =>
    have hh := outer_small_local b out hout
    rw [inventory_append,inventory_append,inventory_append]
    change inventory pre + inventory out.toList + inventory post ≤ inventory pre + (inventoryUnit b+inventory post)
    omega

private lemma outer_large_local (b : CoarseAtom) (out : Option CoarseAtom)
    (h : out ∈ coarseAfter b .outerLarge) : inventory out.toList ≤ inventoryUnit b+1 := by
  cases b with
  | single a =>
    cases a with
    | inner j => have ho : out = some .mixed := by simpa [coarseAfter] using h
                 subst out; simp [inventory,inventoryUnit]
    | outerSmall =>
      rcases (show out = some .mixed ∨ out = none by simpa [coarseAfter] using h) with he | he <;> subst out <;> decide
    | outerLarge => have ho : out = none := by simpa [coarseAfter] using h
                    subst out; decide
  | _ => have ho : out = none := by simpa [coarseAfter] using h
         subst out; simp [inventory]

/-- L3-E-DRIFT-L. An outer large arrival increases by at most one. -/
theorem inventory_outer_large_increase_le_one {s t : List CoarseAtom} {o : ℕ}
    (h : CoarseStep .outerLarge s t o) : inventory t ≤ inventory s+1 := by
  cases h with
  | openBin s _ => simp [inventory,inventoryUnit]
  | place pre b post out _ _ hout =>
    have hh := outer_large_local b out hout
    rw [inventory_append,inventory_append,inventory_append]
    change inventory pre + inventory out.toList + inventory post ≤ inventory pre + (inventoryUnit b+inventory post)+1
    omega

/-- Exact rational check of the one-step high-region exponential factor.
This is the coefficient, not the stopped return moment itself. -/
theorem high_inventory_exp_factor :
    (101/100 : ℚ) * (5*(5/4)+8/(5/4)+10)/23 < 1 := by norm_num

end BFAsymptotic
