import BFAsymptotic.ThresholdShadowReplay
import BFAsymptotic.ThresholdBlockSuffixMean

namespace BFAsymptotic
open BFShared WarmClock WarmLogged
open scoped Classical

noncomputable section

/-- A fixed block with the small skipped letters stored as explicit gaps
before the numbered shadow ticks. Kept external ticks have a specified
size. A regular label is revealed only at its fixed position. -/
structure BandCalendar (m u : ℕ) where
  slots : Fin m ⊕ Fin u ≃ Fin (m+u)
  ordered : StrictMono (fun j => slots (Sum.inl j))
  gaps : Fin (m+u) → List ℝ
  band : Fin u → ℝ

namespace BandCalendar
variable {m u : ℕ} (D : BandCalendar m u)

def physicalItem (size : Fin m → ℝ) (w : Fin m → Fin m) (t : Fin (m+u)) : ℝ :=
  (D.slots.symm t).elim (fun j => size (w j)) D.band

def physicalBeforeGap (initial : State) (size : Fin m → ℝ) (w : Fin m → Fin m) : ℕ → State
  | 0 => initial
  | k+1 => if hk : k < m+u then
      step (runFrom (physicalBeforeGap initial size w k) (D.gaps ⟨k,hk⟩)) (D.physicalItem size w ⟨k,hk⟩)
    else physicalBeforeGap initial size w k

private theorem physical_is_causal (initial : State) (size : Fin m → ℝ) (w v : Fin m → Fin m) (k : ℕ)
    (h : ∀ j, (D.slots (.inl j)).val < k → w j = v j) :
    D.physicalBeforeGap initial size w k = D.physicalBeforeGap initial size v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := ih (fun j hj => h j hj.step)
    by_cases hk : k < m+u
    · simp only [physicalBeforeGap,dif_pos hk,hp]
      apply congrArg (step _)
      unfold physicalItem
      cases he : D.slots.symm ⟨k,hk⟩ with
      | inr i => rfl
      | inl j =>
        have hj : D.slots (.inl j) = ⟨k,hk⟩ := by rw [← he,Equiv.apply_symm_apply]
        simp only [Sum.elim_inl]
        exact congrArg size (h j (by rw [hj]; exact Nat.lt_succ_self _))
    · simpa only [physicalBeforeGap,dif_neg hk] using hp

/-- The kept external action is a function of the revealed labels and
fixed gap data. A default future label used to evaluate its recipe is
irrelevant, even on repeat-label comparison histories. -/
def policy (initial : State) (size : Fin m → ℝ) (wCut : ℝ) : CausalPolicy (Fin m) m u where
  calendar := D.slots
  chronological := D.ordered
  chooseExtra := fun t past _ =>
    match D.slots.symm t with
    | .inl _ => .skip
    | .inr j =>
      let word (i : Fin m) := if hi : D.slots (.inl i) < t then past ⟨i,hi⟩ else i
      let state := runFrom (D.physicalBeforeGap initial size word t.val) (D.gaps t)
      middleRecipe wCut (D.band j) state

private theorem recipe_from_actual (initial : State) (size : Fin m → ℝ) (wCut : ℝ)
    (w : Fin m → Fin m) (s : Table) (j : Fin u) :
    let t := D.slots (.inr j)
    (D.policy initial size wCut).chooseExtra t (fun i => w i.val) s =
      middleRecipe wCut (D.band j) (runFrom (D.physicalBeforeGap initial size w t.val) (D.gaps t)) := by
  dsimp only [policy]
  rw [Equiv.symm_apply_apply]
  dsimp only
  apply congrArg (middleRecipe wCut (D.band j))
  apply congrArg (fun st => runFrom st (D.gaps (D.slots (.inr j))))
  apply D.physical_is_causal
  intro i hi
  exact dif_pos hi

/-- An observer may erase a gap only after a pathwise shield proof.
Each gap step is `WideAgree`-invisible, hence the full gap is invisible.
This premise excludes gap-induced openings, not just gap/core disjointness. -/
inductive ShieldedGap (w : ℝ) : State → List ℝ → Prop where
  | nil (s : State) : ShieldedGap w s []
  | cons (s : State) (x : ℝ) (xs : List ℝ) (hx : 0 ≤ x)
      (h : ∃ i, target s x = some i ∧ 1-s.get i ≤ w)
      (tail : ShieldedGap w (step s x) xs) : ShieldedGap w s (x::xs)

theorem erase_gap {w : ℝ} {s : State} {xs : List ℝ} (h : ShieldedGap w s xs) (z : State)
    (hz : WideAgree w s z) : WideAgree w (runFrom s xs) z := by
  induction h with
  | nil => exact hz
  | cons s x xs hx h _ ih =>
    obtain ⟨i,hi,hw⟩ := h
    apply ih
    rw [step,hi]
    exact wide_ignore_narrow hz i x hx hw

private theorem log_load_extra (s : Table) (size : Fin m → ℝ) (e : Extra)
    (hl : (e.action : Action (Fin m)).Legal size s) :
    loads (replay size s (e.safe size s)) = applyExtra (loads s) e := by
  have h : e.safe size s = e.action := if_pos hl
  rw [h]
  cases e with
  | skip => rfl
  | openBox x => exact loads_openBin ..
  | fillBox i x =>
    obtain ⟨hi,_,_⟩ := hl
    have hj : i < (loads s).length := by simpa [loads] using hi
    simp only [Extra.action,replay,dif_pos hi,loads_fill,applyExtra,dif_pos hj]
    rfl

private theorem recipe_action_legal (s : Table) (size : Fin m → ℝ) (wCut x : ℝ) (physical : State)
    (h : WideAgree wCut physical (loads s)) (hx : 0 < x ∧ x ≤ 1) :
    ((middleRecipe wCut x physical).action : Action (Fin m)).Legal size s := by
  unfold middleRecipe
  cases ht : target physical x with
  | none => exact hx
  | some i =>
    dsimp only
    by_cases hn : 1-physical.get i ≤ wCut
    · simp only [if_pos hn,Extra.action,Action.Legal]
    · rw [if_neg hn]
      let j := Fin.cast h.length_eq i
      have he : physical.get i = (loads s).get j := (wide_at h i).resolve_right (fun he => hn he.1)
      have hfit := ((target_eq_some_iff _ _ _).mp ht).1
      have hj : i.val < s.length := by simpa [j,loads] using j.isLt
      refine ⟨hj,hx.1,?_⟩
      have he' : (loads s).get j = s[i.val].load := by
        change (loads s)[j.val] = _
        simp [loads,j]
      rwa [he,he'] at hfit

set_option maxHeartbeats 1200000 in
/-- U3-H to U1: an actual chronological replay of the explicit causal
policy, on the fixed mask, realizes exactly the same wide view and
opening count. Filler gaps cost no interference slots. -/
theorem high_warm_calendar (initial : State) (size : Fin m → ℝ) (wCut : ℝ) (w : Fin m → Fin m)
    (hsize : ∀ a, wCut < size a) (hband : ∀ i, 0 < D.band i ∧ D.band i ≤ 1)
    (hgap : ∀ k : Fin (m+u), ShieldedGap wCut (D.physicalBeforeGap initial size w k.val) (D.gaps k))
    (k : ℕ) (hk : k ≤ m+u) :
    WideAgree wCut (D.physicalBeforeGap initial size w k) (loads ((D.policy initial size wCut).log initial size w k)) := by
  induction k with
  | zero => simpa only [physicalBeforeGap,CausalPolicy.log,loads_beginWith] using wide_same wCut initial
  | succ k ih =>
    let t : Fin (m+u) := ⟨k,Nat.lt_of_succ_le hk⟩
    let P := D.policy initial size wCut
    let S := P.log initial size w k
    let a := runFrom (D.physicalBeforeGap initial size w k) (D.gaps t)
    have ha : WideAgree wCut a (loads S) := erase_gap (hgap t) _ (ih (Nat.le_of_succ_le hk))
    have htK : k < m+u := Nat.lt_of_succ_le hk
    simp only [physicalBeforeGap,dif_pos htK,CausalPolicy.log]
    change WideAgree wCut (step a (D.physicalItem size w t)) (loads (replay size S (P.chosen S size w k)))
    cases he : D.slots.symm t with
    | inl j =>
      have hx : D.physicalItem size w t = size (w j) := by simp only [physicalItem,he,Sum.elim_inl]
      have hp : P.chosen S size w k = .regular (w j) := by
        rw [CausalPolicy.chosen,dif_pos htK]
        change (match D.slots.symm t with
          | .inl j => Action.regular (w j)
          | .inr _ => (P.chooseExtra t (fun j => w j.val) S).safe size S) = _
        rw [he]
      rw [hx,hp]
      have H : loads (replay size S (.regular (w j))) = step (loads S) (size (w j)) := by
        cases h : target (loads S) (size (w j)) with
        | none => simp only [replay,step,h,loads_openBin]
        | some i =>
          simp only [replay,step,h,loads_fill]
          rfl
      rw [H]
      exact wide_agree_core_step _ _ _ _ ha (hsize _)
    | inr j =>
      have ht : D.slots (.inr j) = t := by rw [← he,Equiv.apply_symm_apply]
      have hx : D.physicalItem size w t = D.band j := by simp only [physicalItem,he,Sum.elim_inr]
      have hp : P.chosen S size w k = (middleRecipe wCut (D.band j) a).safe size S := by
        unfold CausalPolicy.chosen
        simp only [dif_pos htK]
        change (match D.slots.symm t with
          | .inl j => Action.regular (w j)
          | .inr _ => (P.chooseExtra t (fun j => w j.val) S).safe size S) = _
        rw [he]
        have h := D.recipe_from_actual initial size wCut w S j
        rw [ht] at h
        exact congrArg (fun e : Extra => e.safe size S) h
      rw [hx,hp,log_load_extra]
      · exact (middle_recipe_legal _ _ _ _ ha (hband j).1 (hband j).2).2
      · exact recipe_action_legal S size wCut (D.band j) a ha (hband j)

/-- The conditional independent block comparator when the retained
wide stock is nonempty. The statistic on the left is the physical replay
including harmless skipped gaps, not an assumed warm score. -/
theorem high_warm_mean (J : Instance) (D : BandCalendar J.n u) (initial : State) (wCut : ℝ)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hsize : ∀ a, wCut < J.size a)
    (hband : ∀ i, 0 < D.band i ∧ D.band i ≤ 1)
    (hgap : ∀ (π : Order J) (k : Fin (J.n+u)),
      ShieldedGap wCut (D.physicalBeforeGap initial J.size π k.val) (D.gaps k)) :
    permMean J (fun π => (((D.physicalBeforeGap initial J.size π (J.n+u)).length-initial.length:ℕ):ℝ)) ≤
      (13/10:ℝ)*restrictedCost J Finset.univ+2*(u:ℝ)+272*(1+(J.n:ℝ)^(7/8:ℝ)) := by
  have h := warm_new_bins J u (D.policy initial J.size wCut) initial hI
  refine le_trans (le_of_eq (congrArg (permMean J) (funext (fun π => ?_)))) h
  have he := (D.high_warm_calendar initial J.size wCut π hsize hband (hgap π) (J.n+u) le_rfl).length_eq
  unfold warmNewCount
  rw [CausalPolicy.frame_run]
  exact congrArg (fun n : ℕ => ((n-initial.length:ℕ):ℝ)) he

/-- No wide labels: only the retained external positions can open boxes.
No nonempty instance is manufactured to apply the warm theorem. -/
theorem high_warm_empty_mean (D : BandCalendar 0 u) (initial : State) (wCut : ℝ)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hband : ∀ i, 0 < D.band i ∧ D.band i ≤ 1)
    (hgap : ∀ k : Fin (0+u), ShieldedGap wCut (D.physicalBeforeGap initial Fin.elim0 Fin.elim0 k.val) (D.gaps k)) :
    (D.physicalBeforeGap initial Fin.elim0 Fin.elim0 (0+u)).length-initial.length ≤ u := by
  have hw := warm_new_bins_empty u (D.policy initial Fin.elim0 wCut) initial hI
  have he := (D.high_warm_calendar initial Fin.elim0 wCut Fin.elim0 (fun x => x.elim0) hband hgap (0+u) le_rfl).length_eq
  rw [he]
  dsimp only at hw
  change (loads (((D.policy initial Fin.elim0 wCut).run initial Fin.elim0 Fin.elim0).frame (0+u))).length-initial.length ≤ u at hw
  rwa [CausalPolicy.frame_run] at hw

end BandCalendar
end
end BFAsymptotic
