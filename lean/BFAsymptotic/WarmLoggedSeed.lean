import BFAsymptotic.WarmLoggedTrace

namespace BFAsymptotic.WarmLogged
open BFShared WarmTag

/-- Exactly one regular small arrival has opened this new bin, and no
subsequent action has put another item in it. -/
def SingleSeed (b : Box) : Prop := b.log.old = false ∧ b.log.tags = [S]

def SeedFacts (s : Table) : Prop := ∀ j : Fin s.length, SingleSeed (s.get j) →
  (s.get j).load ≤ 1/2 ∧ NormallyOpened (loads s) (idx s j)

private theorem carry_opening {s t : Table} {i : Fin s.length} {j : Fin t.length}
    (hh : j.val = i.val) (h : WarmMove (loads s) (loads t))
    (hi : NormallyOpened (loads s) (idx s i)) : NormallyOpened (loads t) (idx t j) := by
  obtain ⟨before,x,he,ho,hr⟩ := hi
  exact ⟨before,x,hh.trans he,ho,.tail hr h⟩

theorem legal_fill_not_seed (b : Box) (h : Valid b) (r : WarmTag) (x : ℝ) :
    ¬ SingleSeed (put b r x) := by
  intro ⟨hold,htags⟩
  have hne := h.2.2.2.2 hold
  change b.log.tags ++ [r] = [S] at htags
  have hlen := congrArg List.length htags
  have hnil : b.log.tags = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  exact hne hnil

private theorem preserve_fill (s : Table) (i : Fin s.length) (r : WarmTag) (x : ℝ)
    (hL : Legal s) (h : SeedFacts s) (hm : WarmMove (loads s) (loads (fill s i r x))) :
    SeedFacts (fill s i r x) := by
  intro j hj
  by_cases he : i.val = j.val
  · have hj' : (fill s i r x).get j = put (s.get i) r x := by
      simp [fill,List.get_eq_getElem,← he,List.getElem_set_self]
    exact (legal_fill_not_seed _ (hL i) r x (hj' ▸ hj)).elim
  · have hlt : j.val < s.length := by simpa [fill] using j.isLt
    let k : Fin s.length := ⟨j.val,hlt⟩
    have he' : (fill s i r x).get j = s.get k := by
      simp [fill,k,List.get_eq_getElem,List.getElem_set_ne he]
    obtain ⟨hs,ho⟩ := h k (he' ▸ hj)
    exact ⟨he'.symm ▸ hs,carry_opening (show j.val = k.val from rfl) hm ho⟩

private theorem preserve_append (s : Table) (r : WarmTag) (x : ℝ) (h : SeedFacts s)
    (hm : WarmMove (loads s) (loads (openBin s r x)))
    (new : r = S → x ≤ 1/2 ∧ target (loads s) x = none) : SeedFacts (openBin s r x) := by
  intro j hj
  by_cases hlt : j.val < s.length
  · let k : Fin s.length := ⟨j.val,hlt⟩
    have he : (openBin s r x).get j = s.get k := by
      simp [openBin,k,List.get_eq_getElem,List.getElem_append_left hlt]
    obtain ⟨hs,ho⟩ := h k (he ▸ hj)
    exact ⟨he.symm ▸ hs,carry_opening (show j.val = k.val from rfl) hm ho⟩
  · have he : j.val = s.length := by have := j.isLt; simp [openBin] at this; omega
    have he' : (openBin s r x).get j = ⟨x,false,[r]⟩ := by simp [openBin,List.get_eq_getElem,he]
    have hrs : r = S := by have ht := (he' ▸ hj).2; simpa using ht
    obtain ⟨hs,ht⟩ := new hrs
    refine ⟨he'.symm ▸ hs,⟨loads s,x,by simpa [idx,loads] using he,ht,?_⟩⟩
    rw [step,ht,loads_openBin]

theorem seedFacts_begin (s : State) : SeedFacts (beginWith s) := by
  intro j hj
  have hh := hj.1
  simp [beginWith] at hh

/-- A record with only its opening small item really is a normally
opened small singleton in the shared state, not an initial or forced bin. -/
theorem seedFacts_of_segment (old : State) {t : Table} {m u : ℕ}
    (hOld : ∀ y ∈ old, 0 ≤ y ∧ y ≤ 1) (h : Segment (beginWith old) t m u) : SeedFacts t := by
  have hi := legal_beginWith old hOld
  have go {s t : Table} {m u : ℕ} (h : Segment s t m u) (hs : Legal s) (hsd : SeedFacts s) : SeedFacts t := by
    induction h with
    | refl => exact hsd
    | @snoc t z m u a b hz hm ih =>
      have hv := hz.legal hs
      have pr := hm.projects
      cases hm with
      | normalOpen x _ _ ht =>
        apply preserve_append _ _ _ ih pr
        intro h
        refine ⟨?_,ht⟩
        unfold role at h
        split at h <;> simp_all
      | normalFill j x => exact preserve_fill _ j _ x hv ih pr
      | extraOpen x => exact preserve_append _ E x ih pr (by simp)
      | extraFill j x => exact preserve_fill _ j E x hv ih pr
      | skip => exact ih
  exact go h hi (seedFacts_begin old)

/-- At every reachable warm state the new singleton awaiting a second
small item is unique. Initial singletons are intentionally excluded. -/
theorem single_seed_unique (old : State) {t : Table} {m u : ℕ}
    (hOld : ∀ y ∈ old, 0 ≤ y ∧ y ≤ 1) (h : Segment (beginWith old) t m u)
    (i j : Fin t.length) (hi : SingleSeed (t.get i)) (hj : SingleSeed (t.get j)) : i = j := by
  have hf := seedFacts_of_segment old hOld h
  obtain ⟨hi',hoi⟩ := hf i hi
  obtain ⟨hj',hoj⟩ := hf j hj
  have he := warm_terminal_regular_small_unique (loads t) (idx t i) (idx t j) hoi hoj
    (by simpa only [get_loads] using hi') (by simpa only [get_loads] using hj')
  exact Fin.ext (congrArg (fun z : Fin (loads t).length => z.val) he)

end BFAsymptotic.WarmLogged
