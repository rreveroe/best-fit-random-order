import BFAsymptotic.ReplicaRefinement
import Mathlib.Data.Multiset.AddSub

namespace BFAsymptotic

/-- The recorded coarse state is an unordered stock: order among erased
outer tiers and order among duplicate N offsets are not observable. -/
abbrev EnvelopeStock := Multiset CoarseAtom

def allowedPick (a : CoarseLetter) (stock : EnvelopeStock) (b : CoarseAtom) : Prop :=
  b ∈ stock ∧ mayFit a b ∧ ∀ c ∈ stock, alwaysFits a c → ¬coarsePrecedes c b

/-- Unordered presentation of exactly the guarded stock updates. This is
suitable for an explicit table lookup keyed by counts and residual offsets. -/
inductive StockStep (a : CoarseLetter) : EnvelopeStock → EnvelopeStock → Nat → Prop
  | openBin (s : EnvelopeStock) (hn : ∀ b ∈ s, ¬ alwaysFits a b) :
      StockStep a s (.single a ::ₘ s) 1
  | place (s : EnvelopeStock) (b : CoarseAtom) (out : Option CoarseAtom)
      (hp : allowedPick a s b) (ho : out ∈ coarseAfter b a) :
      StockStep a s ((s.erase b) + (out.toList : Multiset CoarseAtom)) 0

private theorem erase_split_bag (pre : List CoarseAtom) (b : CoarseAtom) (post : List CoarseAtom) :
    ((pre++b::post : List CoarseAtom) : EnvelopeStock).erase b = (pre++post : List CoarseAtom) := by
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  change ((pre : EnvelopeStock) + (b ::ₘ (post : EnvelopeStock))).erase b = _
  rw [add_comm, Multiset.cons_add, Multiset.erase_cons_head, add_comm]

/-- Forgetting order cannot invalidate the proved preference or the
opening reward. This is a theorem of the real ordered envelope, not an
assumption that all physical ties suffice. -/
theorem coarse_step_stock {a : CoarseLetter} {s t : List CoarseAtom} {o : ℕ}
    (h : CoarseStep a s t o) : StockStep a (s : EnvelopeStock) (t : EnvelopeStock) o := by
  cases h with
  | openBin s hn =>
    have he : ((s++[CoarseAtom.single a] : List CoarseAtom) : EnvelopeStock) = .single a ::ₘ (s : EnvelopeStock) := by
      rw [← Multiset.coe_add, add_comm]
      rfl
    rw [he]
    exact StockStep.openBin _ (fun b hb => hn b hb)
  | place pre b post out hf hp ho =>
    have h : allowedPick a ((pre++b::post : List CoarseAtom) : EnvelopeStock) b :=
      ⟨by change b ∈ pre++b::post; simp, hf, fun c hc => hp c hc⟩
    have hh := StockStep.place _ b out h ho
    rw [erase_split_bag] at hh
    have hs : ((pre ++ post : List CoarseAtom) : EnvelopeStock) + (out.toList : EnvelopeStock) =
        ((pre ++ out.toList ++ post : List CoarseAtom) : EnvelopeStock) := by
      rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add]
      ac_rfl
    rwa [hs] at hh

/-- The fixed witness has an unordered coarse successor for every reachable
input word. The reward is the increase in the original shared bin list. -/
theorem replica_reachable_stock_step (w : List ReplicaType) (a : ReplicaType) :
    let s := BFShared.runFrom [] (w.map sizeOfType)
    let t := BFShared.step s (sizeOfType a)
    ∃ xs ys : List LiveLayerBox,
      activeLoads (LiveLayerBox.minItem replicaScale) s = xs.map (LiveLayerBox.load replicaScale) ∧
      activeLoads (LiveLayerBox.minItem replicaScale) t = ys.map (LiveLayerBox.load replicaScale) ∧
      StockStep (letterClass (replicaLetter a)) (xs.map atomClass : EnvelopeStock) (ys.map atomClass : EnvelopeStock)
        (t.length-s.length) := by
  obtain ⟨xs,ys,hx,hy,ho⟩ := replica_reachable_coarse_step w a
  exact ⟨xs,ys,hx,hy,coarse_step_stock ho⟩

/-- Excess M multiplicity is not a hidden phase. While at least one M
remains below the additional copies, removing one duplicate M from the
source removes just one from the successor, without changing its reward. -/
theorem stock_step_peel_mixed {a : CoarseLetter} (s t : EnvelopeStock) (o : ℕ)
    (hm : CoarseAtom.mixed ∈ s) (h : StockStep a (.mixed ::ₘ s) t o) :
    ∃ t', StockStep a s t' o ∧ t = .mixed ::ₘ t' := by
  cases h with
  | openBin hn =>
    refine ⟨.single a ::ₘ s, StockStep.openBin _ (fun b hb => hn b (Multiset.mem_cons_of_mem hb)), ?_⟩
    exact Multiset.cons_swap _ _ _
  | place b out hp ho =>
    have hf : allowedPick a s b := by
      refine ⟨?_,hp.2.1,fun c hc => hp.2.2 c (Multiset.mem_cons_of_mem hc)⟩
      rcases Multiset.mem_cons.mp hp.1 with h | h
      · exact h.symm ▸ hm
      · exact h
    refine ⟨s.erase b + (out.toList : EnvelopeStock), StockStep.place _ _ _ hf ho, ?_⟩
    rw [Multiset.erase_cons_tail_of_mem hf.1,Multiset.cons_add]

/-- Add exactly `k` indistinguishable M copies without changing any other
phase field. This is the unbounded part of a saturated table key. -/
def addMixed : ℕ → EnvelopeStock → EnvelopeStock
  | 0, s => s
  | k+1, s => .mixed ::ₘ addMixed k s

private theorem mixed_mem_added (k : ℕ) (s : EnvelopeStock) (hm : CoarseAtom.mixed ∈ s) :
    CoarseAtom.mixed ∈ addMixed k s := by
  cases k with
  | zero => exact hm
  | succ _ => exact Multiset.mem_cons_self _ _

/-- To handle unbounded multiplicities at an old key, it suffices to
analyze a representative with at least one M. The removed surplus copies
must all be restored in the output, even on a decrease. -/
theorem stock_step_peel_all_mixed {a : CoarseLetter} (k : ℕ) (s t : EnvelopeStock) (o : ℕ)
    (hm : CoarseAtom.mixed ∈ s) (h : StockStep a (addMixed k s) t o) :
    ∃ t', StockStep a s t' o ∧ t = addMixed k t' := by
  induction k generalizing t with
  | zero => exact ⟨t,h,rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,he⟩ := stock_step_peel_mixed (addMixed k s) t o (mixed_mem_added k s hm) h
    obtain ⟨t',ht,he'⟩ := ih v hv
    exact ⟨t',ht,by rw [he,he']; rfl⟩

end BFAsymptotic
