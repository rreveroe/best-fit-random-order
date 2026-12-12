import BFAsymptotic.ActiveProjection
import BFAsymptotic.ShieldStep

namespace BFAsymptotic
open BFShared

noncomputable section

/-- For a filler to open a box or enter a wide box, every previously
narrow box must refuse that filler. Exact fits count as acceptance. -/
theorem interfering_filler_refused_by_narrow (s : State) (t x : ℝ)
    (h : target s x = none ∨ ∃ j, target s x = some j ∧ t ≤ 1-s.get j)
    (i : Fin s.length) (hi : 1-s.get i < t) : 1 < s.get i+x := by
  rcases h with hn | ⟨j,hj,hw⟩
  · exact (target_eq_none_iff s x).mp hn i
  · by_contra! hfit
    have hm := ((target_eq_some_iff s x j).mp hj).2.1 i hfit
    linarith only [hw,hi,hm]

/-- U3-H local ordering: at the first touch of one of two untouched
wide boxes, choosing it ahead of another implies that its initial room
is no wider, since the other box also accommodates the filler. -/
theorem wide_old_first_filler_order (s : State) (t x : ℝ) (first later : Fin s.length)
    (hx : x ≤ t) (hroom : t ≤ 1-s.get later) (h : target s x = some first) :
    1-s.get first ≤ 1-s.get later := by
  have hf : s.get later+x ≤ 1 := by linarith only [hx,hroom]
  exact sub_le_sub_left (((target_eq_some_iff s x first).mp h).2.1 later hf) 1

/-- U3-H local depletion charge. The earlier wide box was first hit
while the later box retained its initial load. At the later first touch,
if its filler has size at most t/2, the earlier box must have received
more than t/2 of total volume since the block start. For boxes touched
only by fillers this is entirely filler volume. -/
theorem earlier_filler_box_depleted (before next : State) (t x y : ℝ)
    (i j : Fin before.length) (i' j' : Fin next.length)
    (hx : x ≤ t) (hy : y ≤ t/2)
    (hi : t ≤ 1-before.get i) (hj : t ≤ 1-before.get j)
    (hfirst : target before x = some i) (hlater : target next y = some j')
    (hgrow : before.get i < next.get i') (hstill : next.get j' = before.get j) :
    t/2 < next.get i'-before.get i := by
  have hor := wide_old_first_filler_order before t x i j hx hj hfirst
  have hmiss : 1 < next.get i'+y := by
    by_contra! hfit
    have hm := ((target_eq_some_iff next y j').mp hlater).2.1 i' hfit
    linarith only [hm,hgrow,hstill,hor]
  linarith only [hi,hy,hmiss]

private theorem filter_set_absent {α : Type*} (p : α → Bool) (s : List α) (j : Fin s.length) (y : α)
    (hb : p (s.get j) = false) (ha : p y = false) : (s.set j.val y).filter p = s.filter p := by
  induction s with
  | nil => exact j.elim0
  | cons a s ih =>
    refine Fin.cases (motive := fun j => p ((a::s).get j) = false → ((a::s).set j.val y).filter p = (a::s).filter p) ?_ ?_ j hb
    · intro h
      change p a = false at h
      simp [h,ha]
    · intro j h
      change p (s.get j) = false at h
      simp only [Fin.val_succ,List.set_cons_succ,List.filter_cons,ih j h]

/-- A noninterfering filler step changes no active load and opens no box. -/
theorem narrow_filler_invisible (s : State) (t x : ℝ) (hx : 0 ≤ x) (i : Fin s.length)
    (hi : target s x = some i) (hn : 1-s.get i < t) :
    activeLoads t (step s x) = activeLoads t s ∧ (step s x).length = s.length := by
  have hb : ¬ s.get i+t ≤ 1 := by linarith only [hn]
  have ha : ¬ (s.get i+x)+t ≤ 1 := by linarith only [hn,hx]
  rw [step,hi]
  refine ⟨filter_set_absent _ _ i _ (decide_eq_false hb) (decide_eq_false ha),by simp⟩

/-- For the actual original step sequence, every filler in this block
lands in a box whose residual just before it is strictly below t. -/
inductive QuietFillerBlock (t : ℝ) : State → List ℝ → Prop where
  | nil (s : State) : QuietFillerBlock t s []
  | cons (s : State) (x : ℝ) (xs : List ℝ) : 0 ≤ x →
      (x ≤ t → ∃ i, target s x = some i ∧ 1-s.get i < t) →
      QuietFillerBlock t (step s x) xs → QuietFillerBlock t s (x::xs)

private theorem length_step_delta (s : State) (x : ℝ) : (step s x).length = s.length+opensAt s x := by
  cases h : target s x <;> simp [step,opensAt,h]

/-- U3-L replay: with no interference, ignoring all fillers preserves
both the active view and the exact number of openings. The second
initial state may be the actual warm state or its active projection. -/
theorem quiet_filler_block_replay (t : ℝ) {s : State} {xs : List ℝ} (h : QuietFillerBlock t s xs)
    (z : State) (hz : activeLoads t s = activeLoads t z) :
    let actual := runFrom s xs
    let core := runFrom z (xs.filter (fun x => decide (t < x)))
    activeLoads t actual = activeLoads t core ∧ actual.length+z.length = core.length+s.length := by
  induction h generalizing z with
  | nil s => exact ⟨hz,Nat.add_comm ..⟩
  | cons s x xs hx hwhere _ ih =>
    by_cases hlarge : t < x
    · have hs := active_step_and_reward s t x hlarge.le
      have ht := active_step_and_reward z t x hlarge.le
      have hv : activeLoads t (step s x) = activeLoads t (step z x) := by rw [hs.1,ht.1,hz]
      have ho : opensAt s x = opensAt z x := by rw [hs.2,ht.2,hz]
      obtain ⟨he,hl⟩ := ih (step z x) hv
      change activeLoads t (runFrom (step s x) xs) = _ ∧ (runFrom (step s x) xs).length + z.length = _
      simp only [List.filter_cons,decide_eq_true hlarge,if_true]
      change activeLoads t (runFrom (step s x) xs) = activeLoads t (runFrom (step z x) (xs.filter _)) ∧
        (runFrom (step s x) xs).length+z.length = (runFrom (step z x) (xs.filter _)).length+s.length
      rw [length_step_delta,length_step_delta,ho] at hl
      exact ⟨he,by omega⟩
    · obtain ⟨i,hi,hn⟩ := hwhere (le_of_not_gt hlarge)
      obtain ⟨hactive,hlen⟩ := narrow_filler_invisible s t x hx i hi hn
      obtain ⟨he,hl⟩ := ih z (hactive.trans hz)
      simp only [List.filter_cons,decide_eq_false hlarge]
      exact ⟨he,by rw [hlen] at hl; exact hl⟩

end
end BFAsymptotic
