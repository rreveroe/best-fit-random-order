import BFAbsolute.Tail.Automaton
import BFAbsolute.Tail.Masks

namespace BFAbsolute.Tail

/-- Computable layout of the certified word automaton. -/
structure LetterBits where
  broad : Bool
  narrow : Bool
  small : Bool
  starter : Bool
  target : Bool
  deriving DecidableEq

structure WaitingBits where
  endB : Bool
  endN : Bool
  endS : Bool
  endBN : Bool
  endNB : Bool
  endSS : Bool
  waitB : Bool
  waitN : Bool
  waitS : Bool
  waitT : Bool
  deriving DecidableEq

def LetterBits.view (a : LetterBits) : CoreFlags :=
  ⟨a.broad, a.narrow, a.small, a.starter, a.target⟩

def WaitingBits.view (a : WaitingBits) : WaitingState :=
  ⟨a.endB, a.endN, a.endS, a.endBN, a.endNB, a.endSS, a.waitB, a.waitN, a.waitS, a.waitT⟩

def WaitingBits.empty : WaitingBits := ⟨false, false, false, false, false, false, false, false, false, false⟩

@[simp] theorem WaitingBits.view_empty : WaitingBits.empty.view = WaitingState.empty := by
  simp [WaitingBits.empty, view, WaitingState.empty]

def WaitingBits.hit (s : WaitingBits) (a : LetterBits) : Bool :=
  (s.waitB && a.broad) || (s.waitN && a.narrow) || (s.waitS && a.small) || (s.waitT && a.target)

def WaitingBits.extend (s : WaitingBits) (a : LetterBits) : WaitingBits :=
  ⟨a.broad, a.narrow, a.small, s.endB && a.narrow, s.endN && a.broad, s.endS && a.small,
    s.waitB || (s.endBN && a.broad) || (s.endNB && a.narrow),
    s.waitN || (s.endNB && a.broad), s.waitS || (s.endSS && a.small), s.waitT || a.starter⟩

def WaitingBits.step (s : WaitingBits) (a : LetterBits) : WaitingBits × Bool :=
  if s.hit a then (.empty, true) else (s.extend a, false)

@[simp] theorem WaitingBits.hit_view (s : WaitingBits) (a : LetterBits) :
    s.hit a = true ↔ s.view.hit a.view := by
  simp [hit, view, LetterBits.view, WaitingState.hit, or_assoc]

@[simp] theorem WaitingBits.extend_view (s : WaitingBits) (a : LetterBits) :
    (s.extend a).view = s.view.extend a.view := by
  simp [extend, view, LetterBits.view, WaitingState.extend, or_assoc]

def roleBits (z : Regime) : Role → LetterBits
  | .narrowMin => ⟨true, true, true, false, decide (z = .r0 ∨ z = .r1 ∨ z = .r2 ∨ z = .r4)⟩
  | .otherMin => ⟨true, decide (z = .r4 ∨ z = .r7), true, false, decide (z = .r0 ∨ z = .r1 ∨ z = .r4)⟩
  | .broadMiddle => ⟨true, decide (z = .r4 ∨ z = .r7), decide (z = .r4 ∨ z = .r7), false, decide (z = .r0 ∨ z = .r4)⟩
  | .starter => ⟨false, false, false, true, false⟩
  | .mate => ⟨decide (z ≠ .r0 ∧ z ≠ .r4), decide (z = .r3 ∨ z = .r7),
      decide (z = .r2 ∨ z = .r3 ∨ z = .r7), false, true⟩
  | .neutral => ⟨false, false, false, false, false⟩

@[simp] theorem roleBits_view (z : Regime) (r : Role) : (roleBits z r).view = roleFlags z r := by
  cases r <;> simp [roleBits, LetterBits.view, roleFlags]

/-- Read a callable bit word with the same current position, length and state
as the logical scanner. Unlike that scanner, this function is executable. -/
def scanBits (w : ℕ → LetterBits) : ℕ → ℕ → WaitingBits → ℕ
  | _, 0, _ => 0
  | j, len + 1, s =>
    let (s', h) := s.step (w j)
    scanBits w (j + 1) len s' + h.toNat

theorem scanBits_eq_scanWaiting (w : ℕ → LetterBits) (j n : ℕ) (s : WaitingBits) :
    scanBits w j n s = scanWaiting (fun i => (w i).view) j n s.view := by
  classical
  induction n generalizing j s with
  | zero => rfl
  | succ n ih =>
    by_cases h : s.hit (w j) = true
    · have h' := (s.hit_view (w j)).mp h
      simp only [scanBits, WaitingBits.step, if_pos h, Bool.toNat_true,
        scanWaiting, if_pos h', ih, WaitingBits.view_empty]
    · have h' := mt (s.hit_view (w j)).mpr h
      simp only [scanBits, WaitingBits.step, if_neg h, Bool.toNat_false,
        scanWaiting, if_neg h', Nat.add_zero, ih, WaitingBits.extend_view]

/-- ABS-T-BIT-DECODE. Endpoint state transitions can be computed directly as
bits instead of trusting an imported enumeration of numbered states. -/
theorem bit_score_eq_optimal (z : Regime) (c : ℕ → Role) (lo n : ℕ) :
    scanBits (fun i => roleBits z (c i)) lo (n - lo) WaitingBits.empty =
      earliestScore (waitingEligible (fun i => roleFlags z (c i))) n lo (n - lo) := by
  rw [scanBits_eq_scanWaiting, WaitingBits.view_empty]
  simp only [roleBits_view]
  exact wait_and_reset_score _ _ _

end BFAbsolute.Tail
