import BFAsymptotic.WarmBook
import BFAsymptotic.WarmPhysicalSlots

namespace BFAsymptotic

namespace WarmBin
open WarmTag

/-- A slot born as a bare L or a two-S prefix survives precisely when it
is unused or its very first occupant after birth is a regular S. -/
def keepTail (xs : List WarmTag) : ℕ :=
  match xs with
  | [] | S :: _ => 1
  | _ => 0

def serviceTail (xs : List WarmTag) : ℕ :=
  match xs with
  | S :: _ => 1
  | _ => 0

def keptLarge (b : WarmBin) : ℕ :=
  if b.old then 0 else match b.tags with
  | L :: xs => keepTail xs
  | _ => 0

def keptPair (b : WarmBin) : ℕ :=
  if b.old then 0 else match b.tags with
  | S :: S :: xs => keepTail xs
  | _ => 0

def firstServices (b : WarmBin) : ℕ :=
  if b.old then 0 else match b.tags with
  | L :: xs | S :: S :: xs => serviceTail xs
  | _ => 0

def removedLarge (b : WarmBin) : ℕ := (warmBinTotals b).large - b.keptLarge

def removedPair (b : WarmBin) : ℕ := (warmBinTotals b).pairs - b.keptPair

def removedSmall (b : WarmBin) : ℕ := (warmBinTotals b).other - b.firstServices

/-- Deletion is accounted for on one physical bin at a time. A large
arrival into an old or SS bin pays via `crossed`; an L in an interrupted
new small bin pays via `stopped`. An E-headed bin losing its L slot, an
E fouling a bare L, and an E fouling a new SS have disjoint birth shapes.
The only two potential charges to the same L are when it interrupts
an SS slot, and `2 * crossed` expressly provides two credits there. -/
theorem slot_charge (b : WarmBin) (hL : b.tags.count L ≤ 1) :
    let a := warmBinTotals b
    b.keptLarge ≤ a.large ∧ b.keptPair ≤ a.pairs ∧
    b.removedLarge + b.removedPair ≤ a.stopped + 2 * a.crossed + a.extras ∧
    b.firstServices + b.removedSmall = a.other := by
  rcases b with ⟨old, xs⟩
  cases old with
  | true => simp [warmBinTotals, keptLarge, keptPair, removedLarge, removedPair, removedSmall, firstServices]; omega
  | false =>
    cases xs with
    | nil => simp [warmBinTotals, keptLarge, keptPair, removedLarge, removedPair, removedSmall, firstServices]
    | cons x xs =>
      cases x <;> cases xs with
      | nil => simp [warmBinTotals, keptLarge, keptPair, removedLarge, removedPair, removedSmall, firstServices, keepTail, serviceTail]
      | cons y ys =>
        cases y <;> cases ys with
        | nil => simp_all [warmBinTotals, keptLarge, keptPair, removedLarge, removedPair, removedSmall, firstServices, keepTail, serviceTail]
        | cons z zs =>
          cases z <;> simp_all [warmBinTotals, keptLarge, keptPair, removedLarge, removedPair, removedSmall, firstServices, keepTail, serviceTail] <;> omega

end WarmBin

/-- Additive partition of charges; its local assertions distinguish the
retained first S from every other nonseed S, so it is not paid twice. -/
theorem warm_slot_charge_totals (bs : List WarmBin) (u : ℕ)
    (hL : ∀ b ∈ bs, b.tags.count WarmTag.L ≤ 1) (hu : (warmTotals bs).extras ≤ u) :
    let a := warmTotals bs
    (bs.map (fun b => b.removedLarge + b.removedPair)).sum ≤ a.stopped + 2 * a.crossed + u ∧
    (bs.map WarmBin.firstServices).sum + (bs.map WarmBin.removedSmall).sum = a.other := by
  have aux (xs : List WarmBin) (hx : ∀ b ∈ xs, b.tags.count WarmTag.L ≤ 1) :
      let a := warmTotals xs
      (xs.map (fun b => b.removedLarge + b.removedPair)).sum ≤
        a.stopped + 2 * a.crossed + a.extras ∧
      (xs.map WarmBin.firstServices).sum + (xs.map WarmBin.removedSmall).sum = a.other := by
    induction xs with
    | nil => simp [warmTotals]
    | cons b xs ih =>
      obtain ⟨_, _, hb₁, hb₂⟩ := b.slot_charge (hx b (by simp))
      obtain ⟨hx₁,hx₂⟩ := ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))
      simp only [warmTotals, List.foldr_cons, WarmTotals.plus, List.map_cons, List.sum_cons] at *
      exact ⟨by omega,by omega⟩
  obtain ⟨h₁,h₂⟩ := aux bs hL
  exact ⟨by omega,h₂⟩

end BFAsymptotic
