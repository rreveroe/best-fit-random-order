import BFAsymptotic.WarmTrace
import BFAsymptotic.WarmSlotCharge

namespace BFAsymptotic.WarmLogged
open BFShared WarmTag

/-- An observed box, with exactly the tag suffix placed during this
segment. Physical decisions read only the shared load projection. -/
structure Box where
  load : ℝ
  log : WarmBin

abbrev Table := List Box

def loads (s : Table) : State := s.map Box.load

def book (s : Table) : List WarmBin := s.map Box.log

def beginWith (s : State) : Table := s.map (fun l => ⟨l, true, []⟩)

@[simp] theorem loads_beginWith (s : State) : loads (beginWith s) = s := by simp [loads,beginWith,List.map_map,Function.comp_def]

private theorem binIndex_length (s : Table) : s.length = (loads s).length := by simp [loads]

def idx (s : Table) (i : Fin s.length) : Fin (loads s).length := Fin.cast (binIndex_length s) i

@[simp] theorem get_loads (s : Table) (i : Fin s.length) :
    (loads s).get (idx s i) = (s.get i).load := by simp [loads,idx]

noncomputable def role (x : ℝ) : WarmTag := if 1/2 < x then L else S

def put (b : Box) (r : WarmTag) (x : ℝ) : Box :=
  ⟨b.load+x,b.log.old,b.log.tags ++ [r]⟩

def fill (s : Table) (j : Fin s.length) (r : WarmTag) (x : ℝ) : Table :=
  s.set j.val (put (s.get j) r x)

def openBin (s : Table) (r : WarmTag) (x : ℝ) : Table :=
  s ++ [⟨x,false,[r]⟩]

@[simp] theorem loads_fill (s : Table) (j : Fin s.length) (r : WarmTag) (x : ℝ) :
    loads (fill s j r x) = (loads s).set (idx s j).val ((loads s).get (idx s j)+x) := by
  simp [loads,fill,idx,put,List.map_set]

@[simp] theorem loads_openBin (s : Table) (r : WarmTag) (x : ℝ) :
    loads (openBin s r x) = loads s ++ [x] := by simp [loads,openBin]

/-- Each recorded transition uses the actual `BFShared.target` for a
regular arrival, or one of the allowed external moves. An external skip
counts as one action but contributes no placed E. -/
inductive Move : Table → Table → ℕ → ℕ → Prop
  | normalOpen (s : Table) (x : ℝ) : 0 < x → x ≤ 1 → target (loads s) x = none →
      Move s (openBin s (role x) x) 1 0
  | normalFill (s : Table) (j : Fin s.length) (x : ℝ) : 0 < x → x ≤ 1 →
      target (loads s) x = some (idx s j) → Move s (fill s j (role x) x) 1 0
  | extraOpen (s : Table) (x : ℝ) : 0 < x → x ≤ 1 → Move s (openBin s E x) 0 1
  | extraFill (s : Table) (j : Fin s.length) (x : ℝ) : 0 < x → (s.get j).load+x ≤ 1 →
      Move s (fill s j E x) 0 1
  | skip (s : Table) : Move s s 0 1

inductive Segment : Table → Table → ℕ → ℕ → Prop
  | refl (s : Table) : Segment s s 0 0
  | snoc {s t z m u a b} : Segment s t m u → Move t z a b → Segment s z (m+a) (u+b)

/-- The non-instrumented state follows exactly the shared warm transition. -/
theorem Move.projects {s t : Table} {m u : ℕ} (h : Move s t m u) : WarmMove (loads s) (loads t) := by
  cases h with
  | normalOpen x hx _ ht => simpa [step,ht] using WarmMove.regular (loads s) x hx.le
  | normalFill j x hx _ ht => simpa [step,ht] using WarmMove.regular (loads s) x hx.le
  | extraOpen x hx hy => simpa using WarmMove.extraOpen (loads s) x hx hy
  | extraFill j x hx hh =>
    have hh' : (loads s).get (idx s j)+x ≤ 1 := by rw [get_loads]; exact hh
    simpa only [loads_fill] using WarmMove.extraFill (loads s) (idx s j) x hx hh'
  | skip => exact WarmMove.skip _

/-- Any positive legal regular arrival into any logged state has a logged
realization at exactly the shared target (or at the appended position). -/
theorem realize_regular (s : Table) (x : ℝ) (hx : 0 < x) (hcap : x ≤ 1) :
    ∃ t, Move s t 1 0 ∧ loads t = step (loads s) x := by
  cases ht : target (loads s) x with
  | none => exact ⟨_,.normalOpen s x hx hcap ht,by simp [step,ht]⟩
  | some i =>
    let j : Fin s.length := Fin.cast (binIndex_length s).symm i
    have he : idx s j = i := Fin.ext rfl
    have h := Move.normalFill s j x hx hcap (by rw [he]; exact ht)
    exact ⟨_,h,by simp [step,ht,he]⟩

theorem Segment.projects {s t : Table} {m u : ℕ} (h : Segment s t m u) :
    WarmReach (loads s) (loads t) := by
  induction h with
  | refl => exact .refl
  | snoc _ hm ih => exact .tail ih hm.projects

/-- Bounds on loads, history of genuine L pieces and the fact that every
new box has an opening tag. No condition compares two old boxes. -/
def Valid (b : Box) : Prop :=
  0 ≤ b.load ∧ b.load ≤ 1 ∧ b.log.tags.count L ≤ 1 ∧
  (0 < b.log.tags.count L → 1/2 < b.load) ∧ (b.log.old = false → b.log.tags ≠ [])

def Legal (s : Table) : Prop := ∀ j : Fin s.length, Valid (s.get j)

private theorem actual_kind (x : ℝ) : role x = L → 1/2 < x := by
  unfold role
  split <;> simp_all

private theorem legal_open (s : Table) (h : Legal s) (r : WarmTag) (x : ℝ)
    (hx : 0 < x) (hcap : x ≤ 1) (hL : r = L → 1/2 < x) : Legal (openBin s r x) := by
  intro i
  by_cases hi : i.val < s.length
  · simpa [openBin, List.get_eq_getElem, List.getElem_append_left hi] using h ⟨i.val,hi⟩
  · have he : i.val = s.length := by have := i.isLt; simp [openBin] at this; omega
    have he' : (openBin s r x).get i = ⟨x,false,[r]⟩ := by simp [openBin,List.get_eq_getElem,he]
    rw [he']
    cases r <;> simp_all [Valid, hx.le]

private theorem valid_put (b : Box) (h : Valid b) (r : WarmTag) (x : ℝ) (hx : 0 < x)
    (hcap : b.load+x ≤ 1) (hL : r = L → 1/2 < x) : Valid (put b r x) := by
  rcases h with ⟨h₀,_,hc,hc',_⟩
  have hz : 0 ≤ b.load+x := by linarith
  have hcount : (b.log.tags ++ [r]).count L = b.log.tags.count L + if r = L then 1 else 0 := by
    cases r <;> simp [List.count_append]
  have hloadOld : 0 < b.log.tags.count L → 1/2 < b.load+x := by intro ht; linarith only [hc' ht,hx]
  refine ⟨hz,hcap,?_,?_,fun _ => by simp [put]⟩
  · change (b.log.tags ++ [r]).count L ≤ 1
    by_cases he : r = L
    · have hbig := hL he
      have hzero : b.log.tags.count L = 0 := by
        by_contra ht
        have := hc' (Nat.pos_of_ne_zero ht)
        linarith
      rw [hcount,if_pos he,hzero]
    · simpa [hcount,he] using hc
  · change 0 < (b.log.tags ++ [r]).count L → 1/2 < b.load+x
    by_cases he : r = L
    · have hbig := hL he
      intro _
      linarith
    · simpa [hcount,he] using hloadOld

private theorem legal_fill (s : Table) (h : Legal s) (i : Fin s.length) (r : WarmTag) (x : ℝ)
    (hx : 0 < x) (hcap : (s.get i).load+x ≤ 1) (hL : r = L → 1/2 < x) : Legal (fill s i r x) := by
  intro j
  by_cases hj : i.val = j.val
  · have he : (fill s i r x).get j = put (s.get i) r x := by
      simp [fill,List.get_eq_getElem,← hj,List.getElem_set_self]
    rw [he]
    exact valid_put _ (h i) r x hx hcap hL
  · have jlt : j.val < s.length := by simpa [fill] using j.isLt
    simpa [fill,List.get_eq_getElem,List.getElem_set_ne hj] using h ⟨j.val,jlt⟩

theorem legal_beginWith (s : State) (hs : ∀ y ∈ s, 0 ≤ y ∧ y ≤ 1) : Legal (beginWith s) := by
  intro j
  have h := hs (s.get ⟨j.val,by simpa [beginWith] using j.isLt⟩) (List.get_mem _ _)
  simpa [beginWith,Valid] using h

theorem Move.legal {s t : Table} {m u : ℕ} (h : Move s t m u) (hs : Legal s) : Legal t := by
  cases h with
  | normalOpen x hx hy => exact legal_open s hs _ x hx hy (actual_kind x)
  | normalFill j x hx _ ht =>
    exact legal_fill s hs j _ x hx (by simpa only [get_loads] using ((target_eq_some_iff _ _ _).mp ht).1) (actual_kind x)
  | extraOpen x hx hy => exact legal_open s hs E x hx hy (by simp)
  | extraFill j x hx hy => exact legal_fill s hs j E x hx hy (by simp)
  | skip => exact hs

theorem Segment.legal {s t : Table} {m u : ℕ} (h : Segment s t m u) (hs : Legal s) : Legal t := by
  induction h with
  | refl => exact hs
  | snoc _ hm ih => exact hm.legal ih

/-- Every legal recorded box contains at most one regular large item, independently
of how many old boxes have been present. This is the premise of the tag ledger. -/
theorem legal_one_large (s : Table) (hs : Legal s) : ∀ b ∈ book s, b.tags.count L ≤ 1 := by
  intro b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
  exact (hs j).2.2.1

def tally (f : Box → ℕ) (s : Table) : ℕ := (s.map f).sum

def oldBox (b : Box) : ℕ := if b.log.old then 1 else 0

def countTag (r : WarmTag) (b : Box) : ℕ := b.log.tags.count r

theorem tally_open (f : Box → ℕ) (s : Table) (r : WarmTag) (x : ℝ) :
    tally f (openBin s r x) = tally f s + f ⟨x,false,[r]⟩ := by simp [tally,openBin]

theorem tally_fill (f : Box → ℕ) (s : Table) (j : Fin s.length) (r : WarmTag) (x : ℝ)
    (c : ℕ) (hc : f (put (s.get j) r x) = f (s.get j)+c) : tally f (fill s j r x) = tally f s+c := by
  induction s with
  | nil => exact j.elim0
  | cons a as ih =>
    cases j using Fin.cases with
    | zero =>
      change f (put a r x) = f a+c at hc
      change f (put a r x) + tally f as = f a+tally f as+c
      rw [hc,Nat.add_right_comm]
    | succ j =>
      have hh := ih j hc
      change f a + tally f (fill as j r x) = f a+tally f as+c
      rw [hh,Nat.add_assoc]

private theorem move_counts {s t : Table} {a b : ℕ} (h : Move s t a b) :
    tally oldBox t = tally oldBox s ∧ tally (countTag E) t ≤ tally (countTag E) s+b := by
  have hFill (j : Fin s.length) (r : WarmTag) (x : ℝ) :
      tally oldBox (fill s j r x) = tally oldBox s ∧
      tally (countTag E) (fill s j r x) = tally (countTag E) s + if r=E then 1 else 0 := by
    refine ⟨by simpa using tally_fill oldBox s j r x 0 (by simp [oldBox,put]),?_⟩
    apply tally_fill
    cases r <;> simp [countTag,put,List.count_append]
  cases h with
  | normalOpen x =>
    simp only [tally_open,oldBox,if_false,Bool.false_eq_true,add_zero,true_and]
    unfold role
    split <;> simp [countTag]
  | normalFill j x =>
    obtain ⟨h₁,h₂⟩ := hFill j (role x) x
    refine ⟨h₁,?_⟩
    rw [h₂]
    unfold role
    split <;> simp
  | extraOpen x => simp [tally_open,oldBox,countTag]
  | extraFill j x => exact ⟨(hFill j E x).1,by rw [(hFill j E x).2]; simp⟩
  | skip => simp

private theorem segment_counts {s t : Table} {m u : ℕ} (h : Segment s t m u) :
    tally oldBox t = tally oldBox s ∧ tally (countTag E) t ≤ tally (countTag E) s+u := by
  induction h with
  | refl => simp
  | snoc _ hm ih =>
    obtain ⟨h₁,h₂⟩ := move_counts hm
    exact ⟨h₁.trans ih.1,by omega⟩

def countOrdinary (b : Box) : ℕ := countTag L b + countTag S b

private theorem move_ordinary {s t : Table} {m u : ℕ} (h : Move s t m u) :
    tally countOrdinary t = tally countOrdinary s + m := by
  have hnormal (j : Fin s.length) (x : ℝ) : tally countOrdinary (fill s j (role x) x) = tally countOrdinary s+1 := by
    apply tally_fill
    unfold role
    split <;> simp [countOrdinary,countTag,put,List.count_append] <;> omega
  cases h with
  | normalOpen x =>
    rw [tally_open]
    unfold role
    split <;> simp [countOrdinary,countTag]
  | normalFill j x => exact hnormal j x
  | extraOpen x => simp [tally_open,countOrdinary,countTag]
  | extraFill j x => apply tally_fill; simp [countOrdinary,countTag,put,List.count_append]
  | skip => simp

private theorem segment_ordinary {s t : Table} {m u : ℕ} (h : Segment s t m u) :
    tally countOrdinary t = tally countOrdinary s+m := by
  induction h with
  | refl => simp
  | snoc _ hm ih => rw [move_ordinary hm,ih,Nat.add_assoc]

private theorem initial_ordinary (s : State) : tally countOrdinary (beginWith s) = 0 := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    let b : Box := ⟨y,true,[]⟩
    have hs : beginWith (y::ys) = b :: beginWith ys := rfl
    have hc : tally countOrdinary (b :: beginWith ys) = countOrdinary b + tally countOrdinary (beginWith ys) := by simp [tally]
    rw [hs,hc,ih]
    rfl

private theorem book_ordinary (s : Table) :
    (warmTotals (book s)).large + (warmTotals (book s)).small = tally countOrdinary s := by
  induction s with
  | nil => simp [book,warmTotals,tally]
  | cons b s ih =>
    have hb : (warmBinTotals b.log).large + (warmBinTotals b.log).small = countOrdinary b := by
      rcases b with ⟨v,o,xs⟩
      cases o with
      | true => rfl
      | false =>
        cases xs with
        | nil => rfl
        | cons x xs =>
          cases x <;> cases xs with
          | nil => simp [countOrdinary,countTag,warmBinTotals]
          | cons y ys => cases y <;> simp [countOrdinary,countTag,warmBinTotals]
    simp only [book,List.map_cons,warmTotals,List.foldr_cons,WarmTotals.plus,tally,List.sum_cons] at *
    omega

/-- The ledger counts all and only regular arrivals, even if some are
assigned to an arbitrary initial old bin. -/
theorem ordinary_count (old : State) (final : Table) (m u : ℕ)
    (h : Segment (beginWith old) final m u) :
    (warmTotals (book final)).large + (warmTotals (book final)).small = m := by
  rw [book_ordinary,segment_ordinary h,initial_ordinary,Nat.zero_add]

private theorem tally_initial (s : State) :
    tally oldBox (beginWith s) = s.length ∧ tally (countTag E) (beginWith s) = 0 := by
  induction s with
  | nil => simp [beginWith,tally]
  | cons y ys ih =>
    let b : Box := ⟨y,true,[]⟩
    have hs : beginWith (y::ys) = b :: beginWith ys := rfl
    have hc (f : Box → ℕ) : tally f (b :: beginWith ys) = f b + tally f (beginWith ys) := by simp [tally]
    rw [hs,hc,hc,ih.1,ih.2]
    simp [b,oldBox,countTag,Nat.add_comm]

private theorem book_tallies (s : Table) (h : Legal s) :
    (warmTotals (book s)).opens + tally oldBox s = s.length ∧
    (warmTotals (book s)).extras = tally (countTag E) s := by
  induction s with
  | nil => simp [book,warmTotals,tally]
  | cons b s ih =>
    have hb : Valid b := h ⟨0,Nat.succ_pos _⟩
    have ht : Legal s := fun j => h j.succ
    obtain ⟨hh₁,hh₂⟩ := ih ht
    have hone : (warmBinTotals b.log).opens + oldBox b = 1 ∧
        (warmBinTotals b.log).extras = countTag E b := by
      rcases b with ⟨v,o,xs⟩
      cases o with
      | true => simp [oldBox,countTag,warmBinTotals]
      | false =>
        have hne : xs ≠ [] := hb.2.2.2.2 rfl
        cases xs with
        | nil => exact (hne rfl).elim
        | cons x xs =>
          cases x <;> cases xs with
          | nil => simp [oldBox,countTag,warmBinTotals]
          | cons y ys => cases y <;> simp [oldBox,countTag,warmBinTotals]
    simp only [book, List.map_cons, warmTotals, List.foldr_cons, WarmTotals.plus, tally, List.sum_cons, List.length_cons] at *
    exact ⟨by omega,by omega⟩

/-- For the actual instrumented warm trace the ledger counts just the
increase in shared state length. The deletion table and all budgets for
large duplicates and extra tags are derived, not assumed for old boxes. -/
theorem actual_slot_charge (old : State) (final : Table) (m u : ℕ)
    (hOld : ∀ y ∈ old, 0 ≤ y ∧ y ≤ 1) (h : Segment (beginWith old) final m u) :
    let bs := book final
    let a := warmTotals bs
    a.opens = (loads final).length-old.length ∧ a.extras ≤ u ∧
    (bs.map (fun b => b.removedLarge+b.removedPair)).sum ≤ a.stopped+2*a.crossed+u ∧
    (bs.map WarmBin.firstServices).sum+(bs.map WarmBin.removedSmall).sum = a.other ∧
    a.small = 2*a.pairs+a.stopped+a.singleton+a.other ∧
    2*a.opens+a.gain = 2*a.large+2*a.debit+a.small+a.singleton ∧ a.debit ≤ u := by
  have hv := h.legal (legal_beginWith old hOld)
  let bs := book final
  let a := warmTotals bs
  have hL := legal_one_large final hv
  obtain ⟨h₁,h₂⟩ := segment_counts h
  obtain ⟨hb₁,hb₂⟩ := book_tallies final hv
  obtain ⟨ho₁,ho₂⟩ := tally_initial old
  have hex : a.extras ≤ u := by change (warmTotals (book final)).extras ≤ u; omega
  have hlen : a.opens = (loads final).length-old.length := by
    rw [← binIndex_length]
    change (warmTotals (book final)).opens = final.length-old.length
    omega
  obtain ⟨hdel,hsmall⟩ := warm_slot_charge_totals bs u hL hex
  obtain ⟨hbook₁,hbook₂,hdebit⟩ := warm_accounting bs u hL hex
  exact ⟨hlen,hex,hdel,hsmall,hbook₁,hbook₂,hdebit⟩

/-- Quantitative interface from a physical pruning of the log to a causal
comparison matching. The chronological realization is a separate witness;
its costs are paid by the actual warm log, never by the old box count. -/
theorem logged_match_bound {ι : Type*} [DecidableEq ι]
    {slots : ι → WarmSlots.Slot} {pool : Finset ι} {qs k n}
    (old : State) (final : Table) (m u : ℕ)
    (hOld : ∀ y ∈ old, 0 ≤ y ∧ y ≤ 1) (h : Segment (beginWith old) final m u)
    (horder : qs.Pairwise (fun a b => a.time ≤ b.time)) (hm : WarmSlots.Schedule slots pool qs n)
    (deleted : List ι) (keep : WarmSlots.Request → Bool)
    (hp : WarmSlots.PhysicalSchedule slots (deleted.foldl Finset.erase pool) (qs.filter keep) k)
    (hd : deleted.length ≤ ((book final).map (fun b => b.removedLarge+b.removedPair)).sum)
    (hs : (qs.filter (fun p => !keep p)).length ≤ ((book final).map WarmBin.removedSmall).sum)
    (hk : k ≤ ((book final).map WarmBin.firstServices).sum) :
    n ≤ (warmTotals (book final)).gain+u := by
  obtain ⟨_,_,hslots,hrequests,_,_,_⟩ := actual_slot_charge old final m u hOld h
  have hmatch := WarmSlots.matching_bound_of_physical_pruning horder hm deleted keep hp
  unfold WarmTotals.gain
  omega

end BFAsymptotic.WarmLogged
