import BFShared.State

namespace BFAsymptotic
open BFShared

/-- Filtering is only an analysis view. The discarded boxes stay counted
in the shared run. Equality at the threshold is retained. -/
noncomputable def activeLoads (minimum : ℝ) (s : State) : State :=
  s.filter (fun b => decide (b + minimum ≤ 1))

noncomputable def opensAt (s : State) (x : ℝ) : Nat := if target s x = none then 1 else 0

def midIndex (pre : State) (y : ℝ) (post : State) : Fin (pre ++ y :: post).length :=
  ⟨pre.length, by simp⟩

private lemma mid_load (pre : State) (y : ℝ) (post : State) :
    (pre ++ y :: post).get (midIndex pre y post) = y := by
  change (pre ++ y :: post)[pre.length]'(midIndex pre y post).isLt = y
  simp [List.getElem_append_right]

/-- Characterization of a selected occurrence, rather than just its load:
an earlier feasible bin must be strictly less loaded, whereas a later
one may tie. -/
theorem target_at_split_iff (pre : State) (y : ℝ) (post : State) (x : ℝ) :
    target (pre ++ y::post) x = some (midIndex pre y post) ↔
      y+x ≤ 1 ∧ (∀ z ∈ pre, z+x ≤ 1 → z < y) ∧
        (∀ z ∈ post, z+x ≤ 1 → z ≤ y) := by
  classical
  rw [target_eq_some_iff, mid_load]
  constructor
  · rintro ⟨hy,hm,ht⟩
    refine ⟨hy, ?_, ?_⟩
    · intro z hz hfit
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      let j : Fin (pre ++ y::post).length := ⟨i.val, by have hi := i.isLt; simp; omega⟩
      have hload : (pre ++ y::post).get j = pre.get i := List.getElem_append_left i.isLt
      have hm' := hm j (hload.symm ▸ hfit)
      rw [hload] at hm'
      refine lt_of_le_of_ne hm' (fun he => ?_)
      have hh := ht j (hload.symm ▸ hfit) (hload.trans he)
      have hidx : pre.length ≤ i.val := hh
      omega
    · intro z hz hfit
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      let j : Fin (pre ++ y::post).length := ⟨pre.length+1+i.val, by have hi := i.isLt; simp; omega⟩
      have hload : (pre ++ y::post).get j = post.get i := by
        change (pre ++ y::post)[pre.length+1+i.val]'j.isLt = post[i.val]
        rw [List.getElem_append_right (by omega)]
        have he : pre.length+1+i.val-pre.length = i.val+1 := by omega
        simp [he]
      have hh := hm j (hload.symm ▸ hfit)
      rwa [hload] at hh
  · rintro ⟨hy,hpre,hpost⟩
    have before (j : Fin (pre ++ y::post).length) (h : j.val < pre.length) :
        ∃ z ∈ pre, (pre ++ y::post).get j = z :=
      ⟨pre[j.val], List.getElem_mem _, List.getElem_append_left h⟩
    have after (j : Fin (pre ++ y::post).length) (h : pre.length < j.val) :
        ∃ z ∈ post, (pre ++ y::post).get j = z := by
      have hlen : j.val < pre.length+1+post.length := by
        simpa only [List.length_append, List.length_cons, Nat.add_succ, Nat.succ_add] using j.isLt
      let i : Fin post.length := ⟨j.val-pre.length-1, by omega⟩
      refine ⟨post.get i,List.get_mem _ _,?_⟩
      change (pre ++ y::post)[j.val] = post[i.val]
      rw [List.getElem_append_right h.le]
      have he : j.val-pre.length = i.val+1 := by dsimp [i]; omega
      simp [he]
    refine ⟨hy, ?_, ?_⟩
    · intro j hfit
      rcases lt_trichotomy j.val pre.length with hb | he | ha
      · obtain ⟨z,hz,e⟩ := before j hb
        rw [e] at hfit ⊢
        exact (hpre z hz hfit).le
      · have hj : j = midIndex pre y post := Fin.ext he
        rw [hj, mid_load]
      · obtain ⟨z,hz,e⟩ := after j ha
        rw [e] at hfit ⊢
        exact hpost z hz hfit
    · intro j hfit he
      change pre.length ≤ j.val
      by_contra! hh
      obtain ⟨z,hz,e⟩ := before j hh
      rw [e] at hfit he
      exact (hpre z hz hfit).ne he

theorem step_at_split (pre : State) (y : ℝ) (post : State) (x : ℝ)
    (h : target (pre ++ y::post) x = some (midIndex pre y post)) :
    step (pre ++ y::post) x = pre ++ (y+x)::post := by
  simp only [step, h, mid_load]
  change (pre ++ y::post).set pre.length (y+x) = _
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self]
  rfl

/-- L3-A-ACTIVE: removing all closed occurrences (not necessarily an
initial interval) commutes with the shared step after filtering again.
The original and projected decisions also have the same opening reward. -/
theorem active_step_and_reward (s : State) (minimum x : ℝ) (hx : minimum ≤ x) :
    activeLoads minimum (step s x) = activeLoads minimum (step (activeLoads minimum s) x) ∧
      opensAt s x = opensAt (activeLoads minimum s) x := by
  classical
  cases ht : target s x with
  | none =>
    have hf : target (activeLoads minimum s) x = none := by
      apply (target_eq_none_iff _ _).mpr
      intro i
      have hi : (activeLoads minimum s).get i ∈ activeLoads minimum s := List.get_mem _ _
      have hi' : (activeLoads minimum s).get i ∈ s := (List.mem_filter.mp hi).1
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi'
      exact hj ▸ (target_eq_none_iff _ _).mp ht j
    constructor
    · simp only [step, ht, hf]
      simp [activeLoads, List.filter_append, List.filter_filter]
    · simp [opensAt, ht, hf]
  | some j =>
    let pre := s.take j.val
    let y := s.get j
    let post := s.drop (j.val+1)
    have hs : pre ++ y::post = s := by
      simp only [pre,y,post,List.get_eq_getElem]
      rw [show s.take j.val ++ s[j.val] :: s.drop (j.val+1) = (s.take j.val ++ [s[j.val]]) ++ s.drop (j.val+1) by simp]
      rw [List.take_concat_get' s j.val j.isLt, List.take_append_drop]
    have hsel : target (pre ++ y::post) x = some (midIndex pre y post) := by
      apply (target_at_split_iff pre y post x).mpr
      have hj : pre.length = j.val := by simp [pre, List.length_take]
      have hf : (target s x = some j) := ht
      have hi := (target_eq_some_iff _ _ _).mp hf
      refine ⟨hi.1, ?_, ?_⟩
      · intro z hz hfit
        obtain ⟨i,hz'⟩ := List.mem_iff_get.mp hz
        have hv : i.val < s.length := lt_of_lt_of_le i.isLt (by rw [hj]; exact j.isLt.le)
        let k : Fin s.length := ⟨i.val,hv⟩
        have hk : s.get k = z := by
          rw [← hz']
          change s[i.val] = pre[i.val]
          simp [pre]
        have hh := hi.2.1 k (hk.symm ▸ hfit)
        rw [hk] at hh
        apply lt_of_le_of_ne hh
        intro e
        have hh' := hi.2.2 k (hk.symm ▸ hfit) (hk.trans e)
        have hj' : j.val ≤ i.val := hh'
        omega
      · intro z hz hfit
        have hz' := (List.drop_sublist (j.val+1) s).subset hz
        obtain ⟨i,hi'⟩ := List.mem_iff_get.mp hz'
        exact hi' ▸ hi.2.1 i (hi'.symm ▸ hfit)
    have hparts := (target_at_split_iff pre y post x).mp hsel
    have hy : y + minimum ≤ 1 := (add_le_add_left hx y).trans hparts.1
    let pre' := activeLoads minimum pre
    let post' := activeLoads minimum post
    have hf : activeLoads minimum s = pre' ++ y::post' := by
      rw [← hs]; simp [activeLoads, pre',post',hy,List.filter_append]
    have hsel' : target (pre' ++ y::post') x = some (midIndex pre' y post') :=
      (target_at_split_iff _ _ _ _).mpr ⟨hparts.1,
        fun z hz => hparts.2.1 z (List.mem_filter.mp hz).1,
        fun z hz => hparts.2.2 z (List.mem_filter.mp hz).1⟩
    constructor
    · rw [← hs, step_at_split _ _ _ _ hsel]
      have hfp : activeLoads minimum (pre ++ y::post) = pre' ++ y::post' := by
        simp [activeLoads, pre',post',hy,List.filter_append]
      rw [hfp, step_at_split _ _ _ _ hsel']
      by_cases hy' : y+x+minimum ≤ 1 <;>
        simp [activeLoads, pre',post', List.filter_append, List.filter_filter, hy']
    · rw [opensAt, ht, hf, opensAt, hsel']
      simp

end BFAsymptotic
