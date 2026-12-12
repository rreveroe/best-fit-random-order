import BFAsymptotic.IntegerNodeTable
import BFAsymptotic.PackedClock

namespace BFAsymptotic.ExactNode
open TierKey Finset PackedClock

structure PackedTable (rows letters : ℕ) where
  code : Fin rows → ℕ
  terminal : Fin rows → ℕ
  openings : Fin rows → Fin letters → ℕ
  weights : Fin letters → ℕ
  D : ℕ
  S : ℕ
  debit : ℕ
  shift : ℕ
  cap : ℕ
  radix : ℕ

namespace PackedTable
variable {r l : ℕ} (g : Graph r l) (T : PackedTable r l)

def links (j : Fin r) : List (ℕ × Fin r) := List.ofFn fun a => (T.weights a,g.jump j a)
def reward (j : Fin r) : ℕ := T.S * (List.ofFn fun a => T.weights a*T.openings j a).sum

def value (limit : ℕ) : ℕ → Fin r → ℕ :=
  future T.D T.debit (fun j => stopNode limit (g.stock j)) (links g T) (reward T) T.terminal

def integer (limit : ℕ) : IntegerTable r l where
  vals h j := (value g T limit h j : ℤ) - ((T.D : ℤ)^h*((T.shift : ℤ)+(T.debit : ℤ)*h))
  terminal j := (T.terminal j : ℤ)-T.shift
  paid j a := (T.S : ℤ)*T.openings j a-T.debit
  weights := T.weights
  weightSum := T.D
  denom := T.S

def packedOK (limit H : ℕ) (j : Fin r) : Bool :=
  let P := T.radix^(H+1)
  decide (T.code j % P = rhs T.radix T.D T.debit H (fun j => stopNode limit (g.stock j))
    (links g T) T.reward T.terminal T.code j % P)

private theorem link_weights (j : Fin r) (hw : ∑ a, T.weights a = T.D) :
    ((links g T j).map Prod.fst).sum = T.D := by
  unfold links
  rw [List.map_ofFn,List.sum_ofFn]
  exact hw

private theorem value_check (limit : ℕ) (hw : ∑ a, T.weights a = T.D) (n : ℕ) (j : Fin r) :
    checkRecurrence g (integer g T limit) limit n j = true := by
  cases n with
  | zero => simp [checkRecurrence,integer,value,future]
  | succ n =>
    cases h : stopNode limit (g.stock j) with
    | true =>
      simp only [checkRecurrence,h,if_true,integer,value,future]
      apply decide_eq_true
      push_cast
      ring
    | false =>
      simp only [checkRecurrence,h,integer]
      apply decide_eq_true
      have hw' : (∑ a, (T.weights a : ℤ)) = (T.D : ℤ) := by exact_mod_cast hw
      have step (j : Fin r) (h : stopNode limit (g.stock j) = false) :
          (value g T limit (n+1) j : ℤ) =
          (T.S : ℤ)*(∑ a, (T.weights a : ℤ)*T.openings j a)*(T.D : ℤ)^n +
            ∑ a, (T.weights a : ℤ)*(value g T limit n (g.jump j a) : ℤ) := by
        change (future T.D T.debit (fun j => stopNode limit (g.stock j)) (links g T) T.reward T.terminal (n+1) j : ℤ) = _
        simp only [future,h,reward,links,List.map_ofFn,List.sum_ofFn]
        push_cast
        rfl
      rw [step j h, ← List.ofFn_eq_map,List.sum_ofFn]
      let e (a : Fin l) : ℤ := (value g T limit n (g.jump j a) : ℤ)
      let d : ℤ := T.D
      let S : ℤ := T.S
      let c : ℤ := T.debit
      let K : ℤ := T.shift
      let W (a : Fin l) : ℤ := T.weights a
      let o (a : Fin l) : ℤ := T.openings j a
      change S*(∑ a, W a*o a)*d^n + (∑ a, W a*e a) - d^(n+1)*(K+c*(↑(n+1) : ℤ)) =
        ∑ a, W a*(d^n*(S*o a-c)+(e a-d^n*(K+c*n)))
      have he (a : Fin l) : W a*(d^n*(S*o a-c)+(e a-d^n*(K+c*n))) =
          (S*d^n)*(W a*o a)+W a*e a-W a*(d^n*(K+c*(n+1))) := by ring
      simp_rw [he]
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
      change _ = (S*d^n)*(∑ a, W a*o a)+(∑ a, W a*e a) - (∑ a, W a)*(d^n*(K+c*(n+1)))
      rw [show (∑ a, W a) = d from hw',pow_succ]
      push_cast
      ring

/-- All time slices are certified by the single modular residual. The
normalization removes the artificial shift and prepaid time exactly. -/
theorem packed_table_sound (types : Fin l → LayerLetter) (limit H : ℕ) (mass : Fin l → ℚ) (c : ℚ)
    (boundary : NodeStock → ℚ) (hD : 0 < T.D) (hS : 0 < T.S)
    (hw : ∑ a, T.weights a = T.D) (hmass : ∑ a, mass a = 1)
    (hprob : ∀ a, mass a = (T.weights a : ℚ)/T.D)
    (hj : ∀ j, ¬stopNode limit (g.stock j) = true → ∀ a,
      g.stock (g.jump j a) = sealedNext limit (g.stock j) (types a))
    (hterm : ∀ j, boundary (g.stock j) = ((T.terminal j : ℚ)-T.shift)/T.S)
    (hpay : ∀ j, ¬stopNode limit (g.stock j) = true → ∀ a,
      payNode c (g.stock j) (types a) = ((T.S : ℚ)*T.openings j a-T.debit)/T.S)
    (hdebit : T.debit ≤ T.S) (hcap : ∀ j, T.terminal j ≤ T.cap)
    (hopen : ∀ j a, T.openings j a ≤ 1)
    (hradix : T.D^H*(T.cap+T.S*H) < T.radix)
    (ok : ∀ j, packedOK g T limit H j = true) (j : Fin r) :
    (((T.code j % T.radix^(H+1)/T.radix^H : ℕ) : ℚ) - (T.D : ℚ)^H*((T.shift : ℚ)+(T.debit : ℚ)*H)) /
      ((T.S : ℚ)*(T.D : ℚ)^H) =
      mean mass H (score (fun s a => sealedNext limit s (types a)) (fun s => stopNode limit s = true)
        (fun s a => payNode c s (types a)) boundary H (g.stock j)) := by
  have hrew (j : Fin r) : reward T j ≤ T.D*T.S := by
    unfold reward
    rw [List.sum_ofFn,mul_comm T.D]
    apply Nat.mul_le_mul_left
    rw [← hw]
    exact sum_le_sum (fun a _ => by simpa using Nat.mul_le_mul_left (T.weights a) (hopen j a))
  have hr := read_checkpoint T.radix T.D T.debit H T.cap T.S (fun j => stopNode limit (g.stock j))
    (links g T) T.reward T.terminal T.code hD hdebit hcap hrew (fun j => (link_weights g T j hw).le)
    hradix (fun j => of_decide_eq_true (ok j)) j
  rw [hr]
  have hs := integer_table_sound_for g (integer g T limit) (sealedNext limit) types limit H mass c boundary hD hS hmass hprob hj
    (fun j => by simpa only [integer,Int.cast_sub,Int.cast_natCast] using hterm j)
    (fun j hj a => by simpa only [integer,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using hpay j hj a)
    (fun n _ j => value_check g T limit hw n j) j
  simpa only [integer,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_pow] using hs

end PackedTable
end BFAsymptotic.ExactNode
