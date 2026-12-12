import BFShared
import Mathlib.Data.Finset.Max

namespace BFAsymptotic.WarmSlots

structure Request where
  time : ℕ
  size : ℝ

structure Slot where
  release : ℕ
  room : ℝ

variable {ι : Type*} [DecidableEq ι]

/-- Availability and capacity refer to the fixed, already born slot, not
its hypothetical remaining load after some different placement. -/
def Fits (slots : ι → Slot) (a : ι) (p : Request) : Prop :=
  (slots a).release < p.time ∧ p.size ≤ (slots a).room

/-- Every matched request uses one distinct slot whose release is strictly
prior to the request. A skipped request is allowed even if a slot fits. -/
inductive Schedule (slots : ι → Slot) : Finset ι → List Request → ℕ → Prop
  | nil (pool) : Schedule slots pool [] 0
  | skip {pool p ps n} : Schedule slots pool ps n → Schedule slots pool (p :: ps) n
  | take {pool p ps n} (a) : a ∈ pool → Fits slots a p →
      Schedule slots (pool.erase a) ps n → Schedule slots pool (p :: ps) (n+1)

/-- Causal greedy serves whenever possible, using minimum room among the
currently fitting slots. Equal-room ties are unrestricted. -/
inductive Tight (slots : ι → Slot) : Finset ι → List Request → ℕ → Prop
  | nil (pool) : Tight slots pool [] 0
  | skip {pool p ps n} : (∀ a ∈ pool, ¬ Fits slots a p) →
      Tight slots pool ps n → Tight slots pool (p :: ps) n
  | take {pool p ps n} (a) : a ∈ pool → Fits slots a p →
      (∀ b ∈ pool, Fits slots b p → (slots a).room ≤ (slots b).room) →
      Tight slots (pool.erase a) ps n → Tight slots pool (p :: ps) (n+1)

variable {slots : ι → Slot}

/-- There is a greedy schedule on every finite slot pool. -/
theorem tight_exists (slots : ι → Slot) (pool : Finset ι) (qs : List Request) :
    ∃ k, Tight slots pool qs k := by
  classical
  induction qs generalizing pool with
  | nil => exact ⟨0,.nil _⟩
  | cons p ps ih =>
    let compat := pool.filter (fun a => Fits slots a p)
    by_cases h : compat.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image compat (fun a => (slots a).room) h
      have hm := Finset.mem_filter.mp ha
      obtain ⟨k, hk⟩ := ih (pool.erase a)
      exact ⟨k+1, .take a hm.1 hm.2 (fun b hb hf => hmin b (Finset.mem_filter.mpr ⟨hb,hf⟩)) hk⟩
    · obtain ⟨k, hk⟩ := ih pool
      exact ⟨k, .skip (fun a ha hf => h ⟨a,Finset.mem_filter.mpr ⟨ha,hf⟩⟩) hk⟩

private theorem Schedule.enlarge {pool : Finset ι} {qs n} (h : Schedule slots pool qs n)
    {larger : Finset ι} (hs : pool ⊆ larger) : Schedule slots larger qs n := by
  induction h generalizing larger with
  | nil => exact .nil _
  | skip _ ih => exact .skip (ih hs)
  | take a ha hf _ ih =>
    apply Schedule.take a (hs ha) hf
    apply ih
    intro b hb
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, hs (Finset.mem_erase.mp hb).2⟩

/-- Deleting a slot from any schedule loses at most its unique service. -/
private theorem Schedule.erase_slot {pool : Finset ι} {qs n} (h : Schedule slots pool qs n) (x : ι) :
    ∃ m, n ≤ m+1 ∧ Schedule slots (pool.erase x) qs m := by
  induction h with
  | nil => exact ⟨0, by omega, .nil _⟩
  | skip _ ih =>
    obtain ⟨m, hm, h⟩ := ih
    exact ⟨m, hm, .skip h⟩
  | @take pool p ps n a ha hf rest ih =>
    by_cases he : a = x
    · subst a
      exact ⟨n, le_rfl, .skip rest⟩
    · obtain ⟨m, hm, hr⟩ := ih
      have he' : (pool.erase x).erase a = (pool.erase a).erase x := by
        ext z
        simp only [Finset.mem_erase]
        exact ⟨fun ⟨hza,hzx,hz⟩ => ⟨hzx,hza,hz⟩, fun ⟨hzx,hza,hz⟩ => ⟨hza,hzx,hz⟩⟩
      exact ⟨m+1, by omega, .take a (Finset.mem_erase.mpr ⟨he, ha⟩) hf (he' ▸ hr)⟩

/-- Exchange one slot for an unused replacement that can meet all its
scheduled requests. There is no change in the service count. -/
private theorem Schedule.swap_slot {pool : Finset ι} {qs n} (h : Schedule slots pool qs n)
    (x y : ι) (hy : y ∉ pool)
    (hf : ∀ p ∈ qs, Fits slots x p → Fits slots y p) :
    Schedule slots (insert y (pool.erase x)) qs n := by
  induction h with
  | nil => exact .nil _
  | skip _ ih =>
    exact .skip (ih hy (fun p hp => hf p (List.mem_cons_of_mem _ hp)))
  | @take pool p ps n a ha hfit rest ih =>
    by_cases hx : a = x
    · subst a
      have he : (insert y (pool.erase x)).erase y = pool.erase x := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hne, h | h⟩
          · exact (hne h).elim
          · exact h
        · intro h
          refine ⟨?_, Or.inr h⟩
          rintro rfl
          exact hy h.2
      exact .take y (by simp) (hf p (by simp) hfit) (by rw [he]; exact rest)
    · have hay : a ≠ y := fun he => hy (he ▸ ha)
      have hy' : y ∉ pool.erase a := fun h => hy (Finset.mem_of_mem_erase h)
      have hrec := ih hy' (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      have he : (insert y (pool.erase x)).erase a = insert y ((pool.erase a).erase x) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hna, h | ⟨hnx, hp⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨hnx, hna, hp⟩
        · rintro (rfl | ⟨hnx, hna, hp⟩)
          · exact ⟨Ne.symm hay, Or.inl rfl⟩
          · exact ⟨hna, Or.inr ⟨hnx, hp⟩⟩
      exact .take a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx,ha⟩)) hfit
        (by rw [he]; exact hrec)

/-- For an immutable slot graph with time-ordered requests, tightest-fit
uses at least as many slots as any causal matching, including one computed
with full hindsight. This does not identify the physical warm-BF graph. -/
theorem tight_optimal {pool : Finset ι} {qs k n} (h : Tight slots pool qs k)
    (horder : qs.Pairwise (fun p q => p.time ≤ q.time))
    (competitor : Schedule slots pool qs n) : n ≤ k := by
  induction h generalizing n with
  | nil => cases competitor; exact le_rfl
  | skip hnone _ ih =>
    cases competitor with
    | skip hc => exact ih (List.pairwise_cons.mp horder).2 hc
    | take a ha hf _ => exact (hnone a ha hf).elim
  | @take pool p ps k a ha hfa hmin rest ih =>
    obtain ⟨htime, ht⟩ := List.pairwise_cons.mp horder
    cases competitor with
    | skip hc =>
      obtain ⟨m, hm, hx⟩ := hc.erase_slot a
      exact hm.trans (Nat.succ_le_succ (ih ht hx))
    | take b hb hfb hc =>
      by_cases he : b = a
      · subst b
        exact Nat.succ_le_succ (ih ht hc)
      · have hh : ∀ q ∈ ps, Fits slots a q → Fits slots b q := by
          intro q hq hf
          exact ⟨hfb.1.trans_le (htime q hq), hf.2.trans (hmin b hb hfb)⟩
        have hs := hc.swap_slot a b (Finset.notMem_erase _ _) hh
        have hsub : insert b ((pool.erase b).erase a) ⊆ pool.erase a := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_erase.mpr ⟨he,hb⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)⟩
        exact Nat.succ_le_succ (ih ht (hs.enlarge hsub))

/-- Restore deleted slots and requests at one charge per vertex. The
retained trace's count is an upper bound after both deletions. -/
theorem count_after_deletions {pool : Finset ι} {qs n} (h : Schedule slots pool qs n)
    (deleted : List ι) (keep : Request → Bool) :
    ∃ m, n ≤ m + deleted.length + (qs.filter (fun p => !keep p)).length ∧
      Schedule slots (deleted.foldl Finset.erase pool) (qs.filter keep) m := by
  have hr {pool : Finset ι} {qs n} (h : Schedule slots pool qs n) :
      ∃ m, n ≤ m + (qs.filter (fun p => !keep p)).length ∧ Schedule slots pool (qs.filter keep) m := by
    induction h with
    | nil => exact ⟨0, by simp, .nil _⟩
    | @skip pool p ps n old ih =>
      obtain ⟨m, hm, ht⟩ := ih
      cases hc : keep p with
      | false => exact ⟨m, by simp [hc]; omega, by simpa [hc] using ht⟩
      | true => exact ⟨m, by simpa [hc] using hm, by simpa [hc] using Schedule.skip (p := p) ht⟩
    | @take pool p ps n a ha hf old ih =>
      obtain ⟨m, hm, ht⟩ := ih
      cases hc : keep p with
      | false => exact ⟨m, by simp [hc]; omega, by simpa [hc] using ht.enlarge (Finset.erase_subset _ _)⟩
      | true => exact ⟨m+1, by simp [hc]; omega, by simpa [hc] using Schedule.take a ha hf ht⟩
  have hs {pool : Finset ι} {qs n} (h : Schedule slots pool qs n) :
      ∃ m, n ≤ m + deleted.length ∧ Schedule slots (deleted.foldl Finset.erase pool) qs m := by
    induction deleted generalizing pool n with
    | nil => exact ⟨n, by simp, h⟩
    | cons a as ih =>
      obtain ⟨k, hk, ha⟩ := h.erase_slot a
      obtain ⟨m, hm, ht⟩ := ih ha
      exact ⟨m, by simp; omega, by simpa using ht⟩
  obtain ⟨k, hk, ht⟩ := hr h
  obtain ⟨m, hm, ht'⟩ := hs ht
  exact ⟨m, by omega, ht'⟩

/-- Application form for a retained run: maximum matching in the original
slot graph is bounded by retained greedy service plus deleted vertices. -/
theorem matching_bound_of_retained_tight {pool : Finset ι} {qs k n}
    (hs : qs.Pairwise (fun a b => a.time ≤ b.time)) (h : Schedule slots pool qs n)
    (deleted : List ι) (keep : Request → Bool)
    (ht : Tight slots (deleted.foldl Finset.erase pool) (qs.filter keep) k) :
    n ≤ k + deleted.length + (qs.filter (fun p => !keep p)).length := by
  obtain ⟨m, hm, hretained⟩ := count_after_deletions h deleted keep
  have hmk := tight_optimal ht (hs.filter _) hretained
  omega

end BFAsymptotic.WarmSlots

namespace BFAsymptotic
open BFShared

/-- An untouched older slot is strictly fuller than a regular small
singleton when born. If still compatible, that slot wins over the
singleton, regardless of the warm initial state and intervening moves. -/
theorem warm_cannot_skip_older_slot (before now : State) (seed x : ℝ)
    (hsmall : seed ≤ 1/2) (hopens : target before seed = none)
    (old : Fin before.length) (i j : Fin now.length)
    (hslot : now.get i = before.get old) (hsingle : now.get j = seed)
    (hfeasible : now.get i + x ≤ 1) : target now x ≠ some j := by
  intro htarget
  have hmore := ((target_eq_some_iff now x j).mp htarget).2.1 i hfeasible
  have hbirth := (target_eq_none_iff before seed).mp hopens old
  rw [hslot, hsingle] at hmore
  linarith

/-- A currently compatible unspent slot opened by a large regular item
cannot be bypassed in favour of an unchanged regular small singleton. -/
theorem warm_cannot_skip_large_slot (now : State) (x : ℝ) (i j : Fin now.length)
    (hlarge : 1/2 < now.get i) (hsmall : now.get j ≤ 1/2)
    (hfeasible : now.get i + x ≤ 1) : target now x ≠ some j := by
  intro htarget
  have hmore := ((target_eq_some_iff now x j).mp htarget).2.1 i hfeasible
  exact (not_le_of_gt (hsmall.trans_lt hlarge)) hmore

/-- Shared BF takes a minimum-room fitting member of any collection of
available untouched slots, when its actual destination is in that collection. -/
theorem warm_target_tight_in_pool {ι : Type*} (slots : ι → WarmSlots.Slot)
    (s : State) (p : WarmSlots.Request) (pool : Finset ι) (loc : ι → Fin s.length)
    (hroom : ∀ a ∈ pool, (slots a).room = 1 - s.get (loc a))
    (a : ι) (ha : a ∈ pool) (hdest : target s p.size = some (loc a)) :
    ∀ b ∈ pool, WarmSlots.Fits slots b p → (slots a).room ≤ (slots b).room := by
  intro b hb hf
  obtain ⟨_, hmax, _⟩ := (target_eq_some_iff s p.size (loc a)).mp hdest
  have hcap := hf.2
  rw [hroom b hb] at hcap
  have hle := hmax _ (by linarith : s.get (loc b) + p.size ≤ 1)
  rw [hroom a ha, hroom b hb]
  exact sub_le_sub_left hle 1

end BFAsymptotic
