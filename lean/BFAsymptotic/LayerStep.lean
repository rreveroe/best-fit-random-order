import BFAsymptotic.LiveLayerBox

namespace BFAsymptotic
open BFShared LiveLayerBox

/-- The ordered annotated step. A selected box must be the first box
having minimum residual among the eligible boxes. -/
inductive LayerStep (p : LayerScale) (a : LayerLetter) : List LiveLayerBox → List LiveLayerBox → Nat → Prop
  | openBin (s : List LiveLayerBox) (h : ∀ b ∈ s, b.free p < p.size a) :
      LayerStep p a s (s ++ [.single a]) 1
  | place (pre : List LiveLayerBox) (b : LiveLayerBox) (post : List LiveLayerBox)
      (hfit : p.size a ≤ b.free p)
      (hpre : ∀ c ∈ pre, p.size a ≤ c.free p → b.free p < c.free p)
      (hpost : ∀ c ∈ post, p.size a ≤ c.free p → b.free p ≤ c.free p) :
      LayerStep p a (pre ++ b::post) (pre ++ (after p b a).toList ++ post) 0

lemma load_le_iff_free_le (p : LayerScale) (b c : LiveLayerBox) : b.load p ≤ c.load p ↔ c.free p ≤ b.free p := by
  unfold load
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right (cap_pos p)]

lemma load_lt_iff_free_lt (p : LayerScale) (b c : LiveLayerBox) : b.load p < c.load p ↔ c.free p < b.free p := by
  unfold load
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right (cap_pos p)]

private lemma split_after_map (p : LayerScale) (xs : List LiveLayerBox) (j : Fin (xs.map (load p)).length) :
    ∃ pre b post, xs = pre ++ b::post ∧ pre.length = j.val := by
  have hj : j.val < xs.length := by simpa only [List.length_map] using j.isLt
  refine ⟨xs.take j.val, xs[j.val], xs.drop (j.val+1), ?_, ?_⟩
  · have h := List.take_append_drop (j.val+1) xs
    rw [← List.take_concat_get' xs j.val hj] at h
    simpa only [List.append_assoc, List.singleton_append] using h.symm
  · simp [List.length_take, min_eq_left hj.le]

private lemma active_map_id (p : LayerScale) (xs : List LiveLayerBox)
    (h : ∀ b ∈ xs, b.active p) : activeLoads (minItem p) (xs.map (load p)) = xs.map (load p) := by
  unfold activeLoads
  apply List.filter_eq_self.mpr
  intro y hy
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact decide_eq_true ((active_iff_load p b).mp (h b hb))

private lemma after_active (p : LayerScale) (a : LayerLetter) (b c : LiveLayerBox)
    (h : c ∈ (after p b a).toList) : c.active p := by
  have hx : c.load p ∈ (after p b a).toList.map (load p) := List.mem_map_of_mem h
  rw [after_represents_update p b a] at hx
  exact (active_iff_load p c).mpr (of_decide_eq_true (List.mem_filter.mp hx).2)

private lemma cast_target (s t : State) (h : s = t) (x : ℝ) (j : Fin s.length)
    (ht : target s x = some j) : target t x = some (Fin.cast (congrArg List.length h) j) := by
  subst t
  exact ht

/-- L3-A-LIVE: from every represented physical state and every next type,
there exists an exact ordered live successor, with the *actual* shared
opening indicator. This is not just a capacity simulation. -/
theorem represented_shared_step (p : LayerScale) (s : State) (xs : List LiveLayerBox) (a : LayerLetter)
    (hs : activeLoads (minItem p) s = xs.map (load p)) (hx : ∀ b ∈ xs, b.active p) :
    ∃ ys, LayerStep p a xs ys (opensAt s (itemSize p a)) ∧
      activeLoads (minItem p) (step s (itemSize p a)) = ys.map (load p) ∧ ∀ b ∈ ys, b.active p := by
  obtain ⟨hstep, hreward⟩ := active_step_and_reward s (minItem p) (itemSize p a) (min_le_item p a)
  rw [hs] at hstep hreward
  let w := xs.map (load p)
  cases ht : target w (itemSize p a) with
  | none =>
    have hoff : opensAt s (itemSize p a) = 1 := by rw [hreward]; simp [opensAt, show target (xs.map (load p)) (itemSize p a) = none from ht]
    have hall : ∀ b ∈ xs, b.free p < p.size a := by
      intro b hb
      have hmem : b.load p ∈ w := List.mem_map_of_mem hb
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
      have hj' := (target_eq_none_iff _ _).mp ht j
      rw [hj] at hj'
      exact lt_of_not_ge fun hf => (not_le_of_gt hj') ((fit_iff p b a).mpr hf)
    refine ⟨xs ++ [.single a],hoff ▸ LayerStep.openBin xs hall,?_,?_⟩
    · rw [hstep]
      change activeLoads (minItem p) (step w (itemSize p a)) = _
      rw [show step w (itemSize p a) = w ++ [itemSize p a] by simp [step, ht]]
      simp [w, activeLoads, List.filter_append, ← single_load p a, show ((.single a : LiveLayerBox).load p+minItem p ≤ 1) from (active_iff_load p _).mp (single_active p a)]
      exact fun b hb => (active_iff_load p b).mp (hx b hb)
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hx _ hb
      · exact single_active p a
  | some j =>
    obtain ⟨pre,b,post,hxs,hprelen⟩ := split_after_map p xs j
    have hw : w = pre.map (load p) ++ b.load p :: post.map (load p) := by
      dsimp [w]; rw [hxs,List.map_append,List.map_cons]
    have hsel : target (pre.map (load p) ++ b.load p :: post.map (load p)) (itemSize p a) =
        some (midIndex (pre.map (load p)) (b.load p) (post.map (load p))) := by
      have hh := cast_target w _ hw (itemSize p a) j ht
      have hj : Fin.cast (congrArg List.length hw) j = midIndex (pre.map (load p)) (b.load p) (post.map (load p)) :=
        Fin.ext (by simp [midIndex,hprelen])
      rwa [hj] at hh
    have hparts := (target_at_split_iff _ _ _ _).mp hsel
    have hpre (c : LiveLayerBox) (hc : c ∈ pre) (hf : p.size a ≤ c.free p) : b.free p < c.free p :=
      (load_lt_iff_free_lt p c b).mp (hparts.2.1 _ (List.mem_map_of_mem hc) ((fit_iff p c a).mpr hf))
    have hpost (c : LiveLayerBox) (hc : c ∈ post) (hf : p.size a ≤ c.free p) : b.free p ≤ c.free p :=
      (load_le_iff_free_le p c b).mp (hparts.2.2 _ (List.mem_map_of_mem hc) ((fit_iff p c a).mpr hf))
    have hoff : opensAt s (itemSize p a) = 0 := by rw [hreward]; change opensAt w _ = _; simp [opensAt,ht]
    have hmove := LayerStep.place pre b post ((fit_iff p b a).mp hparts.1) hpre hpost
    rw [← hxs, ← hoff] at hmove
    refine ⟨pre ++ (after p b a).toList ++ post,hmove, ?_, ?_⟩
    · rw [hstep]
      change activeLoads (minItem p) (step w (itemSize p a)) = _
      rw [hw,step_at_split _ _ _ _ hsel]
      have hb₁ (c : LiveLayerBox) (hc : c ∈ pre) : c.active p := hx c (by rw [hxs]; exact List.mem_append_left _ hc)
      have hb₂ (c : LiveLayerBox) (hc : c ∈ post) : c.active p := hx c (by rw [hxs]; simp [hc])
      have hcons : ((b.load p+itemSize p a)::post.map (load p)) = [b.load p+itemSize p a] ++ post.map (load p) := rfl
      rw [hcons]
      simp only [List.map_append]
      change activeLoads (minItem p) (pre.map (load p) ++ ([b.load p+itemSize p a] ++ post.map (load p))) = _
      have happe (l r : State) : activeLoads (minItem p) (l++r) = activeLoads (minItem p) l ++ activeLoads (minItem p) r :=
        List.filter_append _ _
      rw [happe, happe, active_map_id p pre hb₁, active_map_id p post hb₂,
        ← after_represents_update p b a, List.append_assoc]
    · intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact hx c (by rw [hxs]; exact List.mem_append_left _ hc)
      · exact after_active p a b c hc
      · exact hx c (by rw [hxs]; simp [hc])

/-- More-eligible-filling priority is a theorem of the represented step:
no higher-priority phase that fits is omitted, even when the coarse state
later forgets exact outer layer indices. -/
theorem selected_phase_min (p : LayerScale) (a : LayerLetter) (pre : List LiveLayerBox) (b : LiveLayerBox)
    (post : List LiveLayerBox) (hactive : ∀ c ∈ pre ++ b::post, c.active p)
    (hpre : ∀ c ∈ pre, p.size a ≤ c.free p → b.free p < c.free p)
    (hpost : ∀ c ∈ post, p.size a ≤ c.free p → b.free p ≤ c.free p)
    (c : LiveLayerBox) (hc : c ∈ pre ++ b::post) (hfit : p.size a ≤ c.free p) : b.phase ≤ c.phase := by
  have hba := hactive b (by simp)
  have hca := hactive c hc
  by_contra! hh
  have hl := phase_strict_free p c b hca hba hh
  rcases List.mem_append.mp hc with hc | hc
  · exact (not_lt_of_ge (hpre c hc hfit).le) hl
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact (lt_irrefl _) hl
    · exact (not_lt_of_ge (hpost c hc hfit)) hl

end BFAsymptotic
