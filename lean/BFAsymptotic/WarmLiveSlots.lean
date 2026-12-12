import BFAsymptotic.WarmRetainedEdges

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmSlots
open scoped Classical

variable {A : Type*}

/-- At clock t the retained graph has lost exactly the slots served
strictly before t. Unreleased slots can be in the pool but cannot fit. -/
noncomputable def poolBefore (I : Input A) (t : ℕ) : Finset (Clock I) :=
  Finset.univ.filter fun b => Retained I b ∧ ∀ u : Clock I, u.val < t → ¬ Next I b u

@[simp] theorem mem_poolBefore {I : Input A} (t : ℕ) (b : Clock I) :
    b ∈ poolBefore I t ↔ Retained I b ∧ ∀ u : Clock I, u.val < t → ¬ Next I b u := by
  simp [poolBefore]

theorem least_touch_before {I : Input A} {b : Clock I} {t : ℕ}
    (h : ∃ u : Clock I, b < u ∧ u.val < t ∧ I.dest u = I.dest b) :
    ∃ u : Clock I, u.val < t ∧ Next I b u := by
  let s := Finset.univ.filter (fun u : Clock I => b < u ∧ u.val < t ∧ I.dest u = I.dest b)
  have hs : s.Nonempty := by
    obtain ⟨u,h⟩ := h
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let u := s.min' hs
  obtain ⟨hb,ht,hd⟩ := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨u,ht,hb,hd,fun k hbk hku hkd => ?_⟩
  have hkt : k.val < t := (show k.val < u.val from hku).trans ht
  have hkm : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbk,hkt,hkd⟩
  exact (not_lt_of_ge (s.min'_le _ hkm)) hku

/-- Every born and unspent slot has its unchanged birth record, even
when t is a tick at which another bin is about to be served. -/
theorem live_record {I : Input A} {b : Clock I} {t : ℕ} (h : b ∈ poolBefore I t)
    (hborn : b.val < t) (ht : t ≤ I.n) :
    ∃ z,
      (I.frame (b.val+1))[(I.dest b).getD 0]? = some z ∧ (I.frame t)[(I.dest b).getD 0]? = some z := by
  obtain ⟨hb,hu⟩ := (mem_poolBefore t b).mp h
  obtain ⟨a,j,ha,hj⟩ := birth_landing hb.1
  have hland : land I.size (I.frame b.val) (.regular a) = some j := by
    simpa only [Input.dest,ha] using hj
  obtain ⟨z,hz,_⟩ := regular_landing I.size (I.frame b.val) a j hland
  have hz' : (I.frame (b.val+1))[j]? = some z := by simpa only [Input.frame,ha] using hz
  rw [hj,Option.getD_some]
  refine ⟨z,hz',?_⟩
  rw [I.untouched (b.val+1) t j (by omega)]
  · exact hz'
  · intro k hlo hhi hd
    have hk : k < I.n := hhi.trans_le ht
    obtain ⟨u,hut,hn⟩ := least_touch_before
      (show ∃ u : Clock I, b < u ∧ u.val < t ∧ I.dest u = I.dest b from
        ⟨⟨k,hk⟩,hlo,hhi,hd.trans hj.symm⟩)
    exact hu u hut hn

private theorem live_index {I : Input A} {b : Clock I} {t : ℕ} (h : b ∈ poolBefore I t)
    (hborn : b.val < t) (ht : t ≤ I.n) : (I.dest b).getD 0 < (I.frame t).length := by
  obtain ⟨z,_,hz⟩ := live_record h hborn ht
  exact (List.getElem?_eq_some_iff.mp hz).choose

/-- The time-derived physical view required by the already audited
`PhysicalService` verifier. No live-box lookup is supplied by the caller. -/
noncomputable def physicalView (I : Input A) (t : Clock I) (a : A) :
    LiveView I.roomAtBirth (poolBefore I t.val) (I.labelRequest t a) (loads (I.frame t.val)) := by
  let loc (b : Clock I) (hb : b ∈ poolBefore I t.val) (hborn : b.val < t.val) : Fin (I.frame t.val).length :=
    ⟨(I.dest b).getD 0,live_index hb hborn t.isLt.le⟩
  refine ⟨fun b hb hborn => idx _ (loc b hb hborn),?_⟩
  intro b hb hborn
  obtain ⟨z,hz,ht⟩ := live_record hb (show b.val < t.val from hborn) t.isLt.le
  obtain ⟨_,hg⟩ := List.getElem?_eq_some_iff.mp ht
  change (I.frame t.val).get (loc b hb hborn) = z at hg
  rw [WarmLogged.get_loads,hg]
  change 1-(((I.frame (b.val+1))[(I.dest b).getD 0]?).map Box.load).getD 0 = 1-z.load
  simp [hz]

/-- An actual first service has not spent its slot in a prior tick. -/
theorem edge_in_pool {I : Input A} {b t : Clock I} (he : RealEdge I b t) : b ∈ poolBefore I t.val := by
  apply (mem_poolBefore t.val b).mpr
  refine ⟨real_edge_retained he,fun u hu hn => ?_⟩
  have h := next_functional hn he.2.1
  subst u
  exact (Nat.lt_irrefl _ hu)

/-- The pool changes only at the actual first service of one retained slot. -/
theorem poolBefore_succ_mem (I : Input A) (t b : Clock I) :
    b ∈ poolBefore I (t.val+1) ↔ b ∈ poolBefore I t.val ∧ ¬ RealEdge I b t := by
  simp only [mem_poolBefore]
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨⟨h,fun u hu => ht u (by omega)⟩,fun he => ht t (Nat.lt_succ_self _) he.2.1⟩
  · rintro ⟨⟨h,hbefore⟩,he⟩
    refine ⟨h,fun u hu hn => ?_⟩
    by_cases hlt : u.val < t.val
    · exact hbefore u hlt hn
    · have heq : u = t := Fin.ext (by omega)
      subst u
      exact he ((retained_iff_birth_and_first hn).mpr h)

theorem poolBefore_take {I : Input A} {t b : Clock I} (he : RealEdge I b t) :
    poolBefore I (t.val+1) = (poolBefore I t.val).erase b := by
  ext c
  rw [poolBefore_succ_mem,Finset.mem_erase]
  constructor
  · rintro ⟨hc,hn⟩
    exact ⟨fun hh => hn (hh.symm ▸ he),hc⟩
  · rintro ⟨hn,hc⟩
    exact ⟨hc,fun h => hn (next_one_slot h.2.1 he.2.1)⟩

/-- The real take case of the existing physical verifier, justified by
shared BF on the true pre-arrival boxes. -/
theorem physical_take_of_edge {I : Input A} {b t : Clock I} {a : A} (he : RealEdge I b t)
    (ha : SmallAt I t a) :
    PhysicalService I.roomAtBirth (poolBefore I t.val) (I.labelRequest t a) (some b) := by
  let v := physicalView I t a
  have hb := edge_in_pool he
  have hborn : (I.roomAtBirth b).release < (I.labelRequest t a).time := he.2.1.1
  refine .take _ v b hb hborn ?_
  let j := (I.dest b).getD 0
  obtain ⟨d,z,hd,ht,_,hr⟩ := same_until_first he.1 he.2.1
  have hj : j = d := by simp [j,hd]
  have hk := (List.getElem?_eq_some_iff.mp hr).choose
  have he' : ((target (loads (I.frame t.val)) (I.size a)).map Fin.val).getD (I.frame t.val).length = d := by
    exact Option.some.inj (by simpa only [Input.dest,ha.1,land] using ht)
  cases hh : target (loads (I.frame t.val)) (I.size a) with
  | none =>
    rw [hh,Option.map_none,Option.getD_none] at he'
    omega
  | some k =>
    have hv : k.val = d := by simpa only [hh,Option.map_some,Option.getD_some] using he'
    have hloc : (v.bin b hb hborn).val = j := rfl
    change target (loads (I.frame t.val)) (I.size a) = some (v.bin b hb hborn)
    exact hh.trans (congrArg some (Fin.ext (hv.trans (hloc.trans hj).symm)))

end BFAsymptotic.WarmClock
