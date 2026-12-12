import BFAbsolute.Tail.Intervals

namespace BFAbsolute.Tail

/-- Propositional interpretation of the ten bits in the endpoint transition table.
The proper suffix endings and waiting targets are cached separately. -/
structure WaitingState where
  endB : Prop
  endN : Prop
  endS : Prop
  endBN : Prop
  endNB : Prop
  endSS : Prop
  waitB : Prop
  waitN : Prop
  waitS : Prop
  waitT : Prop

def WaitingState.empty : WaitingState := ⟨False, False, False, False, False, False, False, False, False, False⟩

def WaitingState.hit (s : WaitingState) (a : CoreFlags) : Prop :=
  (s.waitB ∧ a.broad) ∨ (s.waitN ∧ a.narrow) ∨ (s.waitS ∧ a.small) ∨ (s.waitT ∧ a.target)

/-- Only consult this update after testing `hit` against the old state. -/
def WaitingState.extend (s : WaitingState) (a : CoreFlags) : WaitingState :=
  ⟨a.broad, a.narrow, a.small, s.endB ∧ a.narrow, s.endN ∧ a.broad, s.endS ∧ a.small,
    s.waitB ∨ (s.endBN ∧ a.broad) ∨ (s.endNB ∧ a.narrow),
    s.waitN ∨ (s.endNB ∧ a.broad), s.waitS ∨ (s.endSS ∧ a.small), s.waitT ∨ a.starter⟩

private def OneEnd (f : ℕ → Prop) (lo j : ℕ) : Prop := lo < j ∧ f (j - 1)
private def TwoEnd (f g : ℕ → Prop) (lo j : ℕ) : Prop := lo + 2 ≤ j ∧ f (j - 2) ∧ g (j - 1)
private def SeedReady (f g h : ℕ → Prop) (lo j : ℕ) : Prop :=
  ∃ i, lo ≤ i ∧ i + 2 < j ∧ f i ∧ g (i + 1) ∧ h (i + 2)
private def StarterReady (f : ℕ → Prop) (lo j : ℕ) : Prop := ∃ i, lo ≤ i ∧ i < j ∧ f i

def waitingHistory (w : ℕ → CoreFlags) (lo j : ℕ) : WaitingState :=
  let B := fun i => (w i).broad
  let N := fun i => (w i).narrow
  let S := fun i => (w i).small
  ⟨OneEnd B lo j, OneEnd N lo j, OneEnd S lo j, TwoEnd B N lo j, TwoEnd N B lo j, TwoEnd S S lo j,
    SeedReady B N B lo j ∨ SeedReady N B N lo j, SeedReady N B B lo j,
    SeedReady S S S lo j, StarterReady (fun i => (w i).starter) lo j⟩

private theorem one_update (f : ℕ → Prop) {lo j : ℕ} (h : lo ≤ j) :
    OneEnd f lo (j + 1) ↔ f j := by simp [OneEnd, Nat.lt_succ_of_le h]

private theorem two_update (f g : ℕ → Prop) (lo j : ℕ) :
    TwoEnd f g lo (j + 1) ↔ OneEnd f lo j ∧ g j := by
  unfold OneEnd TwoEnd
  rw [show j + 1 - 2 = j - 1 by omega, show j + 1 - 1 = j by omega]
  have h : lo + 2 ≤ j + 1 ↔ lo < j := by omega
  rw [h, and_assoc]

private theorem starter_update (f : ℕ → Prop) {lo j : ℕ} (h : lo ≤ j) :
    StarterReady f lo (j + 1) ↔ StarterReady f lo j ∨ f j := by
  constructor
  · rintro ⟨i, hi, hj, hf⟩
    by_cases he : i = j
    · exact Or.inr (he ▸ hf)
    · exact Or.inl ⟨i, hi, by omega, hf⟩
  · rintro (⟨i, hi, hj, hf⟩ | hf)
    · exact ⟨i, hi, by omega, hf⟩
    · exact ⟨j, h, by omega, hf⟩

private theorem seed_update (f g h : ℕ → Prop) (lo j : ℕ) :
    SeedReady f g h lo (j + 1) ↔ SeedReady f g h lo j ∨ (TwoEnd f g lo j ∧ h j) := by
  constructor
  · rintro ⟨i, hi, hj, hf, hg, hh⟩
    by_cases he : i + 2 = j
    · apply Or.inr
      refine ⟨⟨by omega, ?_, ?_⟩, he ▸ hh⟩
      · rwa [show j - 2 = i by omega]
      · rwa [show j - 1 = i + 1 by omega]
    · exact Or.inl ⟨i, hi, by omega, hf, hg, hh⟩
  · rintro (⟨i, hi, hj, hf, hg, hh⟩ | ⟨⟨hle, hf, hg⟩, hh⟩)
    · exact ⟨i, hi, by omega, hf, hg, hh⟩
    · refine ⟨j - 2, by omega, by omega, hf, ?_, ?_⟩
      · rwa [show j - 2 + 1 = j - 1 by omega]
      · rwa [show j - 2 + 2 = j by omega]

private theorem waitingHistory_ext (a b : WaitingState)
    (h0 : a.endB ↔ b.endB) (h1 : a.endN ↔ b.endN) (h2 : a.endS ↔ b.endS)
    (h3 : a.endBN ↔ b.endBN) (h4 : a.endNB ↔ b.endNB) (h5 : a.endSS ↔ b.endSS)
    (h6 : a.waitB ↔ b.waitB) (h7 : a.waitN ↔ b.waitN) (h8 : a.waitS ↔ b.waitS)
    (h9 : a.waitT ↔ b.waitT) : a = b := by
  cases a; cases b
  simp only [WaitingState.mk.injEq]
  exact ⟨propext h0, propext h1, propext h2, propext h3, propext h4, propext h5,
    propext h6, propext h7, propext h8, propext h9⟩

theorem waitingHistory_empty (w : ℕ → CoreFlags) (j : ℕ) : waitingHistory w j j = WaitingState.empty := by
  apply waitingHistory_ext <;>
    simp [waitingHistory, WaitingState.empty, OneEnd, TwoEnd, StarterReady, SeedReady] <;> grind

/-- The nonreset transition extends precisely the suffix endings and old waiting flags. -/
theorem waitingHistory_extend (w : ℕ → CoreFlags) {lo j : ℕ} (h : lo ≤ j) :
    (waitingHistory w lo j).extend (w j) = waitingHistory w lo (j + 1) := by
  apply waitingHistory_ext
  · exact (one_update (fun i => (w i).broad) h).symm
  · exact (one_update (fun i => (w i).narrow) h).symm
  · exact (one_update (fun i => (w i).small) h).symm
  · exact (two_update (fun i => (w i).broad) (fun i => (w i).narrow) lo j).symm
  · exact (two_update (fun i => (w i).narrow) (fun i => (w i).broad) lo j).symm
  · exact (two_update (fun i => (w i).small) (fun i => (w i).small) lo j).symm
  · dsimp only [WaitingState.extend, waitingHistory]
    rw [seed_update, seed_update]
    tauto
  · exact (seed_update (fun i => (w i).narrow) (fun i => (w i).broad) (fun i => (w i).broad) lo j).symm
  · exact (seed_update (fun i => (w i).small) (fun i => (w i).small) (fun i => (w i).small) lo j).symm
  · exact (starter_update _ h).symm

/-- An old waiting bit matches exactly a valid closed interval ending at this
slot; the seed does not get to finish on the slot on which it is created. -/
theorem waitingHistory_hit_iff (w : ℕ → CoreFlags) (lo j : ℕ) :
    (waitingHistory w lo j).hit (w j) ↔ ∃ i, lo ≤ i ∧ waitingEligible w i j := by
  constructor
  · intro h
    rcases h with hB | hN | hS | hT
    · obtain ⟨⟨i, hi, hj, f, g, h⟩ | ⟨i, hi, hj, f, g, h⟩, ht⟩ := hB
      · exact ⟨i, hi, Or.inr ⟨hj, Or.inl ⟨f, g, h, ht⟩⟩⟩
      · exact ⟨i, hi, Or.inr ⟨hj, Or.inr (Or.inl ⟨f, g, h, ht⟩)⟩⟩
    · obtain ⟨⟨i, hi, hj, f, g, h⟩, ht⟩ := hN
      exact ⟨i, hi, Or.inr ⟨hj, Or.inr (Or.inr (Or.inl ⟨f, g, h, ht⟩))⟩⟩
    · obtain ⟨⟨i, hi, hj, f, g, h⟩, ht⟩ := hS
      exact ⟨i, hi, Or.inr ⟨hj, Or.inr (Or.inr (Or.inr ⟨f, g, h, ht⟩))⟩⟩
    · obtain ⟨⟨i, hi, hj, hs⟩, ht⟩ := hT
      exact ⟨i, hi, Or.inl ⟨hj, hs, ht⟩⟩
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨⟨i, hi, h.1, h.2.1⟩, h.2.2⟩))
    obtain ⟨hj, ht⟩ := h
    rcases ht with ⟨f, g, h, ht⟩ | ⟨f, g, h, ht⟩ | ⟨f, g, h, ht⟩ | ⟨f, g, h, ht⟩
    · exact Or.inl ⟨Or.inl ⟨i, hi, hj, f, g, h⟩, ht⟩
    · exact Or.inl ⟨Or.inr ⟨i, hi, hj, f, g, h⟩, ht⟩
    · exact Or.inr (Or.inl ⟨⟨i, hi, hj, f, g, h⟩, ht⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi, hj, f, g, h⟩, ht⟩))

/-- Scan the next `slots` positions; a finish is counted once, then all bits reset. -/
noncomputable def scanWaiting (w : ℕ → CoreFlags) : ℕ → ℕ → WaitingState → ℕ
  | _, 0, _ => 0
  | j, slots + 1, state => by
    classical
    exact if state.hit (w j) then scanWaiting w (j + 1) slots WaitingState.empty + 1
      else scanWaiting w (j + 1) slots (state.extend (w j))

private theorem waiting_start_lt {w : ℕ → CoreFlags} {a b : ℕ} (h : waitingEligible w a b) : a < b := by
  rcases h with h | h
  · exact h.1
  · have := h.1
    omega

private theorem no_earlier_finish_at_start (w : ℕ → CoreFlags) (j : ℕ) :
    ∀ b < j, ¬∃ a, j ≤ a ∧ waitingEligible w a b := by
  rintro b hb ⟨a, ha, h⟩
  have hab := waiting_start_lt h
  omega

private theorem scan_waiting_optimal_aux (w : ℕ → CoreFlags) (lo j slots : ℕ) (hj : lo ≤ j)
    (hprior : ∀ b < j, ¬∃ a, lo ≤ a ∧ waitingEligible w a b) :
    let Y := scanWaiting w j slots (waitingHistory w lo j)
    IntervalPack (waitingEligible w) (j + slots) lo Y ∧
      ∀ m, IntervalPack (waitingEligible w) (j + slots) lo m → m ≤ Y := by
  classical
  dsimp only
  induction slots generalizing lo j with
  | zero =>
    simp only [Nat.add_zero, scanWaiting]
    refine ⟨.empty _, ?_⟩
    intro m hm
    cases hm with
    | empty => exact le_refl _
    | @cons _ a b _ ha _ hb he _ => exact (hprior b hb ⟨a, ha, he⟩).elim
  | succ slots ih =>
    have hsize : j + (slots + 1) = j + 1 + slots := by omega
    rw [scanWaiting, hsize]
    by_cases h : (waitingHistory w lo j).hit (w j)
    · rw [if_pos h, ← waitingHistory_empty w (j + 1)]
      obtain ⟨a, ha, he⟩ := (waitingHistory_hit_iff w lo j).mp h
      obtain ⟨hgood, hmax⟩ := ih (j + 1) (j + 1) le_rfl (no_earlier_finish_at_start w (j + 1))
      refine ⟨.cons ha (waiting_start_lt he).le (by omega) he hgood, ?_⟩
      intro m hm
      cases hm with
      | empty => exact Nat.zero_le _
      | @cons _ a' b' m' ha' _ _ he' hrest =>
        have hb : j ≤ b' := le_of_not_gt fun hb => hprior b' hb ⟨a', ha', he'⟩
        exact Nat.succ_le_succ (hmax m' (hrest.lower_start (Nat.succ_le_succ hb)))
    · rw [if_neg h, waitingHistory_extend w hj]
      have hno : ∀ b < j + 1, ¬∃ a, lo ≤ a ∧ waitingEligible w a b := by
        intro b hb hex
        by_cases hb' : b < j
        · exact hprior b hb' hex
        · have he : b = j := by omega
          subst b
          exact h ((waitingHistory_hit_iff w lo j).mpr hex)
      exact ih lo (j + 1) (hj.trans (Nat.le_succ j)) hno

/-- ABS-T-WORD. The wait-and-reset score equals the closed interval optimum for
any flag word and any starting position, with no stochastic assumptions. -/
theorem wait_and_reset_score (w : ℕ → CoreFlags) (lo n : ℕ) :
    scanWaiting w lo (n - lo) WaitingState.empty = earliestScore (waitingEligible w) n lo (n - lo) := by
  by_cases h : lo ≤ n
  · have hsum : lo + (n - lo) = n := Nat.add_sub_of_le h
    have ha := scan_waiting_optimal_aux w lo lo (n - lo) le_rfl (no_earlier_finish_at_start w lo)
    dsimp only at ha
    rw [hsum, waitingHistory_empty] at ha
    have hg := earliest_finish_optimal (waitingEligible w) n lo (n - lo) le_rfl
    exact le_antisymm (hg.2 _ ha.1) (ha.2 _ hg.1)
  · have hz : n - lo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    simp [hz, scanWaiting, earliestScore]

end BFAbsolute.Tail
