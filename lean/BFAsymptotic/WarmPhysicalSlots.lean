import BFAsymptotic.WarmSlotMatching

namespace BFAsymptotic.WarmSlots
open BFShared

variable {ι : Type*} [DecidableEq ι]

/-- Only currently released retained slots have physical representatives:
future slots need not yet have a bin, even when the current state is empty. -/
structure LiveView (slots : ι → Slot) (pool : Finset ι) (p : Request) (s : State) where
  bin : ∀ a ∈ pool, (slots a).release < p.time → Fin s.length
  room_eq : ∀ a (ha : a ∈ pool) (hborn : (slots a).release < p.time),
    (slots a).room = 1 - s.get (bin a ha hborn)

/-- Evidence for one service in the retained physical graph, on the
shared BF state. A skipped request is a seed (opening or joining an
unchanged small singleton); other deleted requests do not appear here. -/
inductive PhysicalService (slots : ι → Slot) (pool : Finset ι) (p : Request) : Option ι → Prop
  | opening (s : State) (v : LiveView slots pool p s) :
      target s p.size = none → PhysicalService slots pool p none
  | seed (before s : State) (v : LiveView slots pool p s) (seed : ℝ) (j : Fin s.length) :
      seed ≤ 1/2 → target before seed = none → s.get j = seed → target s p.size = some j →
      (∀ a (ha : a ∈ pool) (hf : Fits slots a p),
        (∃ old : Fin before.length, s.get (v.bin a ha hf.1) = before.get old) ∨
         1/2 < s.get (v.bin a ha hf.1)) → PhysicalService slots pool p none
  | take (s : State) (v : LiveView slots pool p s) (a : ι) (ha : a ∈ pool)
      (hborn : (slots a).release < p.time) :
      target s p.size = some (v.bin a ha hborn) → PhysicalService slots pool p (some a)

omit [DecidableEq ι] in
private theorem LiveView.bin_feasible {slots : ι → Slot} {pool : Finset ι} {p : Request}
    {s : State} (v : LiveView slots pool p s) (a : ι) (ha : a ∈ pool) (hf : Fits slots a p) :
    s.get (v.bin a ha hf.1) + p.size ≤ 1 := by
  have hx := hf.2
  rw [v.room_eq a ha hf.1] at hx
  linarith

/-- A sequence of actual retained services, with explicit witness data for
how the physical trace restricts to its immutable slots. It neither
asserts that every bin is retained nor that interruptions are regular BF. -/
inductive PhysicalSchedule (slots : ι → Slot) : Finset ι → List Request → ℕ → Prop
  | nil (pool) : PhysicalSchedule slots pool [] 0
  | skip {pool p ps n} : PhysicalService slots pool p none →
      PhysicalSchedule slots pool ps n → PhysicalSchedule slots pool (p :: ps) n
  | take {pool p ps n} (a) : PhysicalService slots pool p (some a) →
      PhysicalSchedule slots (pool.erase a) ps n → PhysicalSchedule slots pool (p :: ps) (n+1)

/-- The retained physical services are exactly tight-slot greedy, even
with arbitrary old bins: each step uses only the shared target and the
birth load of slots that are still unspent. -/
theorem physical_tight {slots : ι → Slot} {pool : Finset ι} {qs k}
    (h : PhysicalSchedule slots pool qs k) : Tight slots pool qs k := by
  induction h with
  | nil => exact .nil _
  | @skip pool p ps n h _ ih =>
    apply Tight.skip _ ih
    intro a ha hf
    cases h with
    | opening s v ht =>
      exact (not_le_of_gt ((target_eq_none_iff s p.size).mp ht (v.bin a ha hf.1)))
        (v.bin_feasible a ha hf)
    | seed before s v seed j hsmall hopen hload ht hw =>
      have hx := v.bin_feasible a ha hf
      rcases hw a ha hf with ⟨old,he⟩ | hlarge
      · exact warm_cannot_skip_older_slot before s seed p.size hsmall hopen old _ j he hload hx ht
      · exact warm_cannot_skip_large_slot s p.size _ j hlarge (by rw [hload]; exact hsmall) hx ht
  | @take pool p ps n a h _ ih =>
    cases h with
    | take s v _ ha hborn ht =>
      have ⟨hcap,hmax,_⟩ := (target_eq_some_iff s p.size (v.bin a ha hborn)).mp ht
      have hf : Fits slots a p := ⟨hborn, by rw [v.room_eq a ha hborn]; linarith⟩
      refine .take a ha hf (fun b hb hbf => ?_) ih
      rw [v.room_eq a ha hborn, v.room_eq b hb hbf.1]
      exact sub_le_sub_left (hmax _ (v.bin_feasible b hb hbf)) 1

/-- Maximum size of any causal comparison matching once a charged physical
pruning has been specified. Old boxes do not contribute to the retained
service count simply by being present. -/
theorem matching_bound_of_physical_pruning {slots : ι → Slot} {pool : Finset ι} {qs k n}
    (hs : qs.Pairwise (fun a b => a.time ≤ b.time)) (h : Schedule slots pool qs n)
    (deleted : List ι) (keep : Request → Bool)
    (hp : PhysicalSchedule slots (deleted.foldl Finset.erase pool) (qs.filter keep) k) :
    n ≤ k + deleted.length + (qs.filter (fun p => !keep p)).length :=
  matching_bound_of_retained_tight hs h deleted keep (physical_tight hp)

end BFAsymptotic.WarmSlots
