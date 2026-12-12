import BFAbsolute.Cert.RoleIntegers
import Init.Data.Vector.OfFn

namespace BFAbsolute.Cert

open BFAbsolute.Tail

/-- A compact finite transition table. It need only contain a closed collection
of reachable states; additional unreachable states are harmless. -/
structure WindowTable (n : ℕ) where
  state : Fin n → WaitingBits
  initial : Fin n
  next : Fin n → Fin 6 → Fin n × Bool

/-- Certificate contract for a generated table. Both the target state and
whether the window score increases are matched to the proved transition. -/
structure WindowTable.Sound {n : ℕ} (T : WindowTable n) (z : Regime) : Prop where
  start_eq : T.state T.initial = WaitingBits.empty
  step_eq : ∀ s a,
    ((T.next s a).map T.state id) = tableStep z (T.state s) a

/-- Tabulate one integer value per state at each window length. This does not
expand the recursive transform into an exponentially large word tree. -/
def windowVector {n : ℕ} (T : WindowTable n) (weight : Fin 6 → ℕ) (den scale : ℕ) : ℕ → Vector ℕ n
  | 0 => Vector.replicate n scale
  | m + 1 =>
    let old := windowVector T weight den scale m
    Vector.ofFn fun s => ceilDiv (∑ a : Fin 6,
      (weight a * hitNumerator (T.next s a).2) * old.get (T.next s a).1) (6 * den)

def evalWindow {n : ℕ} (T : WindowTable n) (weight : Fin 6 → ℕ) (den scale m : ℕ) : ℕ :=
  (windowVector T weight den scale m).get T.initial

private theorem vectorGet_ofFn {n : ℕ} {A : Type*} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  exact Vector.getElem_ofFn i.isLt

private theorem windowVector_eq {n : ℕ} (T : WindowTable n) (z : Regime) (h : T.Sound z)
    (weight : Fin 6 → ℕ) (den scale m : ℕ) (s : Fin n) :
    (windowVector T weight den scale m).get s = transformUp weight den scale (tableStep z) m (T.state s) := by
  induction m generalizing s with
  | zero => simp [windowVector, transformUp, Vector.get]
  | succ m ih =>
    simp only [windowVector, vectorGet_ofFn, transformUp]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hstep := h.step_eq s a
    have hn : (tableStep z (T.state s) a).1 = T.state (T.next s a).1 := (congrArg Prod.fst hstep).symm
    have hh : (tableStep z (T.state s) a).2 = (T.next s a).2 := (congrArg Prod.snd hstep).symm
    rw [hn, hh]
    exact congrArg (fun x => (weight a * hitNumerator (T.next s a).2) * x) (ih (T.next s a).1)

/-- The finite table evaluator computes precisely the upper transform used by
`table149_window_rate_sound`; table compilation adds no trust to the proof. -/
theorem evalWindow_eq {n : ℕ} (T : WindowTable n) (z : Regime) (h : T.Sound z)
    (weight : Fin 6 → ℕ) (den scale m : ℕ) :
    evalWindow T weight den scale m = transformUp weight den scale (tableStep z) m WaitingBits.empty := by
  rw [evalWindow, windowVector_eq T z h, h.start_eq]

end BFAbsolute.Cert
