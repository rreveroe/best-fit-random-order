import BFAsymptotic.WarmOriginalClock

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmSlots
open scoped Classical

variable {A : Type*}

abbrev Clock (I : Input A) := Fin I.n

def SmallAt (I : Input A) (t : Clock I) (a : A) : Prop :=
  I.action t = .regular a ∧ I.size a ≤ 1/2

/-- A retained L slot can be born only at an actual ordinary opening. -/
def LargeBirth (I : Input A) (b : Clock I) : Prop :=
  ∃ a, I.action b = .regular a ∧ 1/2 < I.size a ∧ I.dest b = some (I.frame b).length

/-- The new SS slot is born at the second seed's actual placement. An old
bin, even with load equal to a small singleton, cannot produce this slot. -/
def PairBirth (I : Input A) (b : Clock I) : Prop :=
  ∃ a j z, SmallAt I b a ∧ I.dest b = some j ∧ (I.frame b)[j]? = some z ∧ SingleSeed z

def Birth (I : Input A) (b : Clock I) : Prop := LargeBirth I b ∨ PairBirth I b

/-- The first strictly later action that puts another item in the same
physical box. The tests include external fills, and skip does not touch. -/
def Next (I : Input A) (b t : Clock I) : Prop :=
  b < t ∧ I.dest t = I.dest b ∧ ∀ k : Clock I, b < k → k < t → I.dest k ≠ I.dest b

/-- Slots with no further occupant and slots with a first regular small
occupant are both retained; L/E first occupancy deletes the slot. -/
def Retained (I : Input A) (b : Clock I) : Prop :=
  Birth I b ∧ ∀ t, Next I b t → ∃ a, SmallAt I t a

noncomputable def Input.roomAtBirth (I : Input A) (b : Clock I) : Slot :=
  ⟨b.val,1 - (((I.frame (b.val+1))[(I.dest b).getD 0]?).map Box.load).getD 0⟩

def Input.labelRequest (I : Input A) (t : Clock I) (a : A) : Request := ⟨t.val,I.size a⟩

/-- Actual first services of retained slots, not counterfactual placements
and not the padded samples used in probability comparisons. -/
def RealEdge (I : Input A) (b t : Clock I) : Prop :=
  Birth I b ∧ Next I b t ∧ ∃ a, SmallAt I t a

noncomputable def retainedEdges (I : Input A) : Finset (Clock I × Clock I) :=
  Finset.univ.filter fun p => RealEdge I p.1 p.2

@[simp] theorem mem_retainedEdges (I : Input A) (b t : Clock I) :
    (b,t) ∈ retainedEdges I ↔ RealEdge I b t := by simp [retainedEdges]

theorem next_functional {I : Input A} {b t u : Clock I} (ht : Next I b t) (hu : Next I b u) : t = u := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact hu.2.2 t ht.1 h ht.2.1
  · exact ht.2.2 u hu.1 h hu.2.1

theorem next_one_slot {I : Input A} {b c t : Clock I} (hb : Next I b t) (hc : Next I c t) : b = c := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact hb.2.2 c h hc.1 (hc.2.1.symm.trans hb.2.1)
  · exact hc.2.2 b h hb.1 (hb.2.1.symm.trans hc.2.1)

theorem real_edge_retained {I : Input A} {b t : Clock I} (h : RealEdge I b t) : Retained I b :=
  ⟨h.1, fun _ hp => (next_functional h.2.1 hp) ▸ h.2.2⟩

theorem retained_iff_birth_and_first {I : Input A} {b t : Clock I} (h : Next I b t) :
    RealEdge I b t ↔ Retained I b :=
  ⟨real_edge_retained,fun hr => ⟨hr.1,h,hr.2 _ h⟩⟩

theorem birth_landing {I : Input A} {b : Clock I} (h : Birth I b) :
    ∃ a j, I.action b = .regular a ∧ I.dest b = some j := by
  rcases h with h | h
  · obtain ⟨a,ha,_,hj⟩ := h; exact ⟨a,_,ha,hj⟩
  · obtain ⟨a,j,_,ha,hj,_,_⟩ := h; exact ⟨a,j,ha.1,hj⟩

private theorem legal_of_lookup {s : Table} (hs : Legal s) {j : ℕ} {b : Box}
    (h : s[j]? = some b) : Valid b := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp h
  change s.get ⟨j,hj⟩ = b at he
  exact he ▸ hs ⟨j,hj⟩

/-- The actual slot stays unchanged until its first consumer. This is
also the representation of currently unspent slots used in the existing
physical pruning verifier. -/
theorem same_until_first {I : Input A} {b t : Clock I} (hb : Birth I b) (hn : Next I b t) :
    ∃ j z, I.dest b = some j ∧ I.dest t = some j ∧
      (I.frame (b.val+1))[j]? = some z ∧ (I.frame t.val)[j]? = some z := by
  obtain ⟨a,j,ha,hj⟩ := birth_landing hb
  have hd := hn.2.1.trans hj
  have hl : land I.size (I.frame b.val) (.regular a) = some j := by
    simpa only [Input.dest,ha] using hj
  obtain ⟨z,hz,_⟩ := regular_landing I.size (I.frame b.val) a j hl
  have hh : (I.frame (b.val+1))[j]? = some z := by simpa only [Input.frame,ha] using hz
  refine ⟨j,z,hj,hd,hh,?_⟩
  rw [I.untouched (b.val+1) t.val j (Nat.succ_le_of_lt hn.1)]
  · exact hh
  · intro k hlo hhi hk
    have hk' : k < I.n := hhi.trans t.isLt
    exact hn.2.2 ⟨k,hk'⟩ (show b.val < k from hlo) (show k < t.val from hhi) (hk.trans hj.symm)

/-- A first service really is feasible in capacity at the frozen birth
load, and strictly after release on the original (not small-item) clock. -/
theorem real_edge_fits {I : Input A} (hl : I.Legal) {b t : Clock I} (hr : RealEdge I b t) :
    ∃ a, SmallAt I t a ∧ Fits I.roomAtBirth b (I.labelRequest t a) := by
  obtain ⟨j,z,hb,ht,hbirth,hbefore⟩ := same_until_first hr.1 hr.2.1
  obtain ⟨a,ha⟩ := hr.2.2
  have hact : I.action t = .regular a := ha.1
  have hd : land I.size (I.frame t.val) (.regular a) = some j := by simpa only [Input.dest,hact] using ht
  obtain ⟨after,hh,hput⟩ := regular_landing I.size (I.frame t.val) a j hd
  have hafter : (I.frame (t.val+1))[j]? = some after := by simpa only [Input.frame,hact] using hh
  have hcap := (legal_of_lookup (I.frame_legal hl _ (Nat.succ_le_of_lt t.isLt)) hafter).2.1
  have hload : after = put z (role (I.size a)) (I.size a) := hput z hbefore
  rw [hload] at hcap
  change z.load+I.size a ≤ 1 at hcap
  refine ⟨a,ha,hr.2.1.1,?_⟩
  change I.size a ≤ 1 - (((I.frame (b.val+1))[(I.dest b).getD 0]?).map Box.load).getD 0
  rw [hb]
  simp only [Option.getD_some,hbirth,Option.map_some]
  linarith

/-- Standalone audit statement: the actual retained edges have the stated
release and capacity, with no duplicate slot and no duplicate demand label.
Only legality and distinct regular labels of the original word are required. -/
theorem retained_clock_matching (I : Input A) (hl : I.Legal) (huniq : I.Distinct) :
    (∀ b t, (b,t) ∈ retainedEdges I → Retained I b ∧
      ∃ a, SmallAt I t a ∧ Fits I.roomAtBirth b (I.labelRequest t a)) ∧
    (∀ b t u, (b,t) ∈ retainedEdges I → (b,u) ∈ retainedEdges I → t = u) ∧
    (∀ b c t u a, (b,t) ∈ retainedEdges I → (c,u) ∈ retainedEdges I →
      SmallAt I t a → SmallAt I u a → b = c ∧ t = u) := by
  refine ⟨?_,?_,?_⟩
  · intro b t h
    have he := (mem_retainedEdges I b t).mp h
    exact ⟨real_edge_retained he,real_edge_fits hl he⟩
  · intro b t u ht hu
    exact next_functional ((mem_retainedEdges I b t).mp ht).2.1 ((mem_retainedEdges I b u).mp hu).2.1
  · intro b c t u a ht hu hta hua
    have he := huniq t u a hta.1 hua.1
    subst u
    exact ⟨next_one_slot ((mem_retainedEdges I b t).mp ht).2.1 ((mem_retainedEdges I c t).mp hu).2.1,rfl⟩

/-- LS versus SS demand eligibility is decided by the pre-fixed label
set. A real physical service need not respect that reservation; the two
comparison matchings do. -/
def Eligible {A} [DecidableEq A] (reserved : Finset A) (ls : Bool) (I : Input A) (t : Clock I) : Prop :=
  ∃ a, SmallAt I t a ∧ (a ∈ reserved ↔ ls = true)

theorem reserved_demand_disjoint [DecidableEq A] (reserved : Finset A) (I : Input A) (t : Clock I) :
    Eligible reserved true I t → ¬ Eligible reserved false I t := by
  rintro ⟨a,ha,hl⟩ ⟨b,hb,hs⟩
  have he : a = b := Action.regular.inj (ha.1.symm.trans hb.1)
  subst b
  exact Bool.false_ne_true (hs.mp (hl.mpr rfl))

theorem reserved_labels_disjoint [DecidableEq A] (reserved : Finset A) (I : Input A) (t u : Clock I) (a : A)
    (hL : Eligible reserved true I t) (hS : Eligible reserved false I u)
    (ht : SmallAt I t a) (hu : SmallAt I u a) : False := by
  obtain ⟨l,hl,hL⟩ := hL
  obtain ⟨s,hs,hS⟩ := hS
  have eL := Action.regular.inj (hl.1.symm.trans ht.1)
  have eS := Action.regular.inj (hs.1.symm.trans hu.1)
  subst l; subst s
  exact Bool.false_ne_true (hS.mp (hL.mpr rfl))

end BFAsymptotic.WarmClock
