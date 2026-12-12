import BFAsymptotic.NodeTable

namespace BFAsymptotic.ExactNode
open TierKey Finset

/-- A signed integer checkpoint per row and time slice. There is no
recursive reduction of an earlier slice during a local verification. -/
structure IntegerTable (rows letters : ℕ) where
  vals : ℕ → Fin rows → ℤ
  paid : Fin rows → Fin letters → ℤ
  terminal : Fin rows → ℤ
  weights : Fin letters → ℕ
  weightSum : ℕ
  denom : ℕ

def checkRecurrence {rows letters : ℕ} (g : Graph rows letters) (T : IntegerTable rows letters)
    (limit n : ℕ) (j : Fin rows) : Bool :=
  match n with
  | 0 => decide (T.vals 0 j = T.terminal j)
  | h+1 =>
    if stopNode limit (g.stock j) then
      decide (T.vals (h+1) j = (T.weightSum : ℤ)^(h+1)*T.terminal j)
    else decide (T.vals (h+1) j = ((List.finRange letters).map fun a =>
      (T.weights a : ℤ)*((T.weightSum : ℤ)^h*T.paid j a+T.vals h (g.jump j a))).sum)

/-- Exact kernel recurrence verification with integer denominators. In
particular, each signed checkpoint is interpreted as a rational before
any comparison to a physical statistic. -/
theorem integer_table_sound_for {rows letters : ℕ} (g : Graph rows letters) (T : IntegerTable rows letters)
    (next : NodeStock → LayerLetter → NodeStock) (types : Fin letters → LayerLetter) (limit H : ℕ) (mass : Fin letters → ℚ) (c : ℚ) (boundary : NodeStock → ℚ)
    (hD : 0 < T.weightSum) (hd : 0 < T.denom)
    (hmass : ∑ a, mass a = 1) (hprob : ∀ a, mass a = (T.weights a : ℚ)/T.weightSum)
    (hj : ∀ j, ¬stopNode limit (g.stock j) = true → ∀ a,
      g.stock (g.jump j a) = next (g.stock j) (types a))
    (hterm : ∀ j, boundary (g.stock j) = (T.terminal j : ℚ)/T.denom)
    (hpay : ∀ j, ¬stopNode limit (g.stock j) = true → ∀ a,
      payNode c (g.stock j) (types a) = (T.paid j a : ℚ)/T.denom)
    (hok : ∀ n ≤ H, ∀ j, checkRecurrence g T limit n j = true) (j : Fin rows) :
    (T.vals H j : ℚ)/((T.denom : ℚ)*(T.weightSum : ℚ)^H) =
      mean mass H (score (fun s a => next s (types a)) (fun s => stopNode limit s = true)
        (fun s a => payNode c s (types a)) boundary H (g.stock j)) := by
  let v (n : ℕ) (j : Fin rows) := (T.vals n j : ℚ)/((T.denom : ℚ)*(T.weightSum : ℚ)^n)
  have D0 : (T.weightSum : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have d0 : (T.denom : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz (j : Fin rows) : v 0 j = boundary (g.stock j) := by
    have he : T.vals 0 j = T.terminal j := of_decide_eq_true (hok 0 (Nat.zero_le _) j)
    simp [v,hterm,he]
  refine recurrence_sound mass hmass (fun s a => next s (types a)) (fun s => stopNode limit s = true)
    (fun s a => payNode c s (types a)) boundary g.stock g.jump v H (fun _ => True)
    (fun j _ hn a => ⟨trivial,hj j hn a⟩)
    (fun j _ => hz j) ?_ ?_ H le_rfl j trivial
  · intro n hn j _ hs
    cases n with
    | zero => exact hz j
    | succ n =>
      have he := hok (n+1) hn j
      rw [checkRecurrence,if_pos hs] at he
      have hh : T.vals (n+1) j = (T.weightSum : ℤ)^(n+1)*T.terminal j := of_decide_eq_true he
      unfold v
      rw [hterm,hh]
      push_cast
      field_simp
  · intro n hn j _ hs
    have he := hok (n+1) (Nat.succ_le_of_lt hn) j
    rw [checkRecurrence,if_neg hs] at he
    let w (a : Fin letters) : ℤ := (T.weights a : ℤ)*((T.weightSum : ℤ)^n*T.paid j a+T.vals n (g.jump j a))
    have hh : T.vals (n+1) j = ((List.finRange letters).map w).sum := of_decide_eq_true he
    have heq (a : Fin letters) : (w a : ℚ)/((T.denom : ℚ)*(T.weightSum : ℚ)^(n+1)) =
        mass a*(payNode c (g.stock j) (types a)+v n (g.jump j a)) := by
      rw [hprob,hpay j hs a]
      unfold w v
      push_cast
      rw [pow_succ]
      field_simp
    unfold v
    rw [hh,← List.ofFn_eq_map,List.sum_ofFn,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
    exact sum_congr rfl (fun a _ => by simpa only [div_eq_mul_inv] using heq a)

/-- Compatibility for the uncollapsed first-node checker. -/
theorem integer_table_sound {rows letters : ℕ} (g : Graph rows letters) (T : IntegerTable rows letters)
    (types : Fin letters → LayerLetter) (limit H : ℕ) (mass : Fin letters → ℚ) (c : ℚ) (boundary : NodeStock → ℚ)
    (hD : 0 < T.weightSum) (hd : 0 < T.denom)
    (hmass : ∑ a, mass a = 1) (hprob : ∀ a, mass a = (T.weights a : ℚ)/T.weightSum)
    (hj : ∀ j, jumpOK g types limit j = true)
    (hterm : ∀ j, boundary (g.stock j) = (T.terminal j : ℚ)/T.denom)
    (hpay : ∀ j, ¬stopNode limit (g.stock j) = true → ∀ a,
      payNode c (g.stock j) (types a) = (T.paid j a : ℚ)/T.denom)
    (hok : ∀ n ≤ H, ∀ j, checkRecurrence g T limit n j = true) (j : Fin rows) :
    (T.vals H j : ℚ)/((T.denom : ℚ)*(T.weightSum : ℚ)^H) =
      mean mass H (score (fun s a => nextNode s (types a)) (fun s => stopNode limit s = true)
        (fun s a => payNode c s (types a)) boundary H (g.stock j)) :=
  integer_table_sound_for g T nextNode types limit H mass c boundary hD hd hmass hprob
    (fun j => jump_sound g types limit j (hj j)) hterm hpay hok j

end BFAsymptotic.ExactNode
