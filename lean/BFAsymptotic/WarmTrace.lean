import BFShared
import Mathlib.Logic.Relation

namespace BFAsymptotic
open BFShared

/-- Local transitions that a causal policy is permitted to use. This is a
relation on the shared state, not another rule for deciding a regular move.
Causality concerns the policy selecting the external moves, not this relation. -/
inductive WarmMove : State → State → Prop
  | regular (s : State) (x : ℝ) (hx : 0 ≤ x) : WarmMove s (step s x)
  | skip (s : State) : WarmMove s s
  | extraOpen (s : State) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) : WarmMove s (s ++ [x])
  | extraFill (s : State) (i : Fin s.length) (x : ℝ) (hx : 0 < x)
      (hcap : s.get i + x ≤ 1) : WarmMove s (s.set i.val (s.get i + x))

abbrev WarmReach := Relation.ReflTransGen WarmMove

/-- The second state retains all earlier bin indices with nondecreasing loads. -/
def LoadsExtend (s t : State) : Prop :=
  ∃ h : s.length ≤ t.length, ∀ i : Fin s.length, s.get i ≤ t.get (i.castLE h)

private theorem append_extends (s : State) (x : ℝ) : LoadsExtend s (s ++ [x]) := by
  refine ⟨by simp, ?_⟩
  intro i
  simp

private theorem fill_extends (s : State) (k : Fin s.length) (x : ℝ) (hx : 0 ≤ x) :
    LoadsExtend s (s.set k.val (s.get k + x)) := by
  refine ⟨by simp, ?_⟩
  intro i
  change s[i.val] ≤ (s.set k.val (s.get k + x))[i.val]'(by simp)
  by_cases h : k.val = i.val
  · have he : k = i := Fin.ext h
    subst k
    rw [List.getElem_set_self]
    exact le_add_of_nonneg_right hx
  · simp [List.getElem_set_ne h]

private theorem move_extends {s t : State} (h : WarmMove s t) : LoadsExtend s t := by
  cases h with
  | regular x hx =>
    unfold step
    cases target s x with
    | none => exact append_extends s x
    | some k => exact fill_extends s k x hx
  | skip => exact ⟨le_rfl, fun _ => le_rfl⟩
  | extraOpen x _ _ => exact append_extends s x
  | extraFill k x hx _ => exact fill_extends s k x hx.le

/-- U1-MONO: old indices persist and their loads never decrease, even when
external moves can force an opening or choose a non-BF destination. -/
theorem warm_reach_extends {s t : State} (h : WarmReach s t) : LoadsExtend s t := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => le_rfl⟩
  | tail _ hbc ih =>
    obtain ⟨hab, h₁⟩ := ih
    obtain ⟨hbc', h₂⟩ := move_extends hbc
    exact ⟨hab.trans hbc', fun i => (h₁ i).trans (h₂ (i.castLE hab))⟩

/-- U1-SEP: a bin opened by a normal BF step has combined load strictly
above one with each older bin, now and at the end of any warm continuation. -/
theorem warm_normal_open_separates (before final : State) (x : ℝ)
    (hopen : target before x = none) (hcont : WarmReach (step before x) final) :
    ∃ hlen : before.length + 1 ≤ final.length,
      ∀ i : Fin before.length,
        1 < final.get (i.castLE (Nat.le_trans (Nat.le_succ _) hlen)) +
            final.get ⟨before.length, hlen⟩ := by
  rw [step, hopen] at hcont
  obtain ⟨hm, h⟩ := warm_reach_extends hcont
  have hn : before.length + 1 ≤ final.length := by simpa using hm
  refine ⟨hn, fun i => ?_⟩
  let old : Fin (before ++ [x]).length := ⟨i, by simpa using Nat.lt_succ_of_lt i.isLt⟩
  let fresh : Fin (before ++ [x]).length := ⟨before.length, by simp⟩
  have h₁ := h old
  have h₂ := h fresh
  have hOld : (before ++ [x]).get old = before.get i := by
    change (before ++ [x])[i.val]'old.isLt = before[i.val]
    rw [List.getElem_append_left i.isLt]
  have hNew : (before ++ [x]).get fresh = x := by
    change (before ++ [x])[before.length]'fresh.isLt = x
    simp [List.getElem_append_right]
  rw [hOld] at h₁
  rw [hNew] at h₂
  exact ((target_eq_none_iff before x).mp hopen i).trans_le (add_le_add h₁ h₂)

/-- The later of two final singleton-small boxes cannot be opened by a
regular BF arrival. Forced openings are deliberately not included. -/
theorem warm_normal_open_not_two_small (before final : State) (x : ℝ)
    (hopen : target before x = none) (hcont : WarmReach (step before x) final) :
    ∃ hlen : before.length + 1 ≤ final.length,
      ∀ i : Fin before.length,
        ¬ (final.get (i.castLE (Nat.le_trans (Nat.le_succ _) hlen)) ≤ 1/2 ∧
           final.get ⟨before.length, hlen⟩ ≤ 1/2) := by
  obtain ⟨h, hp⟩ := warm_normal_open_separates before final x hopen hcont
  refine ⟨h, fun i hi => ?_⟩
  have hsum := add_le_add hi.1 hi.2
  rw [add_halves] at hsum
  exact (not_le_of_gt (hp i)) hsum

/-- A final index with a witness that it was appended at a regular opening. -/
def NormallyOpened (final : State) (j : Fin final.length) : Prop :=
  ∃ (before : State) (x : ℝ), j.val = before.length ∧
    target before x = none ∧ WarmReach (step before x) final

/-- U1-SINGLE: at most one box opened by a regular arrival ends at or below
half load. In particular there cannot be two new boxes whose entire history
is a single regular S; no separation between initial boxes is assumed. -/
theorem warm_terminal_regular_small_unique (final : State) (i j : Fin final.length)
    (hi : NormallyOpened final i) (hj : NormallyOpened final j)
    (hsi : final.get i ≤ 1/2) (hsj : final.get j ≤ 1/2) : i = j := by
  by_contra hne
  have rule (a b : Fin final.length) (hab : a.val < b.val)
      (hb : NormallyOpened final b) (ha₀ : final.get a ≤ 1/2)
      (hb₀ : final.get b ≤ 1/2) : False := by
    obtain ⟨before, x, he, ho, hc⟩ := hb
    obtain ⟨hlen, hsep⟩ := warm_normal_open_not_two_small before final x ho hc
    let earlier : Fin before.length := ⟨a.val, he ▸ hab⟩
    have hea : earlier.castLE (Nat.le_trans (Nat.le_succ _) hlen) = a := Fin.ext rfl
    have heb : (⟨before.length, hlen⟩ : Fin final.length) = b := Fin.ext he.symm
    exact hsep earlier ⟨hea.symm ▸ ha₀, heb.symm ▸ hb₀⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact rule i j hlt hj hsi hsj
  · exact rule j i hgt hi hsj hsi

end BFAsymptotic
