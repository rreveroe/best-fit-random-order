import BFAsymptotic.BudgetedPackedClock
import BFAsymptotic.PackedNodeTable

namespace BFAsymptotic.ExactNode.PackedTable
open TierKey PackedClock Finset

private theorem pack_list {A : Type*} (B h : ℕ) (xs : List A) (f : A → ℕ → ℕ) :
    pack B h (fun n => (xs.map fun x => f x n).sum) = (xs.map (fun x => pack B h (f x))).sum := by
  induction xs with
  | nil =>
    induction h with
    | zero => rfl
    | succ h ih =>
      change 0+B*pack B h (fun _ => 0) = 0
      have he : pack B h (fun _ => 0) = 0 := ih
      rw [he,mul_zero,add_zero]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,pack_add,ih]

private theorem list_sum_mod {A : Type*} (xs : List A) (n : ℕ) (f g : A → ℕ)
    (h : ∀ a, f a ≡ g a [MOD n]) :
    (xs.map f).sum ≡ (xs.map g).sum [MOD n] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (h a).add ih

/-- The mathematical recurrence always yields a valid packed table when
all its coefficients are supplied. This is purely symbolic and does not
evaluate the exponentially large recurrence on a concrete graph. -/
private theorem full_code_congr {J : Type*} (B D c H : ℕ) (stop : J → Bool)
    (edge : J → List (ℕ × J)) (gain base : J → ℕ) (j : J) :
    let code (k : J) := pack B (H+1) (fun h => future D c stop edge gain base h k)
    code j ≡ rhs B D c H stop edge gain base code j [MOD B^(H+1)] := by
  dsimp only
  cases h : stop j with
  | true =>
    rw [rhs,if_pos h]
    have he (i : ℕ) : future D c stop edge gain base i j = D^i*(base j+c*i) := by
      cases i <;> simp [future,h]
    simp_rw [he]
    exact .rfl
  | false =>
    rw [rhs, if_neg (by rw [h]; decide),pack]
    have he (i : ℕ) : future D c stop edge gain base (i+1) j =
        gain j*D^i + ((edge j).map fun (w,k) => w*future D c stop edge gain base i k).sum := by simp [future,h]
    simp_rw [he]
    rw [pack_add,pack_scale,pack_list]
    simp_rw [show ∀ p : ℕ × J, pack B H (fun i => p.1*future D c stop edge gain base i p.2) =
      p.1 * pack B H (fun i => future D c stop edge gain base i p.2) from fun p => pack_scale _ _ _ _]
    have hm := list_sum_mod (edge j) (B^H)
      (fun e => e.1*pack B H (fun i => future D c stop edge gain base i e.2))
      (fun e => e.1*pack B (H+1) (fun i => future D c stop edge gain base i e.2))
      (fun e => (pack_shorten B H (H+1) (Nat.le_succ _) _).symm.mul_left e.1)
    have hh := ((hm.add_left (gain j*pack B H (fun h' => D^h'))).mul_left' B).add_left (base j)
    rw [← pow_succ'] at hh
    exact hh

/-- A budgeted proposal proves the same normalized rational expectation
as a full table. The old exact-node theorem applies to the symbolic full
recurrence, whose root digit coincides with the budgeted proposal. -/
theorem packed_budget_sound {r l : ℕ} (g : Graph r l) (T : PackedTable r l)
    (budget : Fin r → ℕ) (types : Fin l → LayerLetter) (limit H : ℕ) (mass : Fin l → ℚ) (c : ℚ)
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
    (hl : ∀ j, stopNode limit (g.stock j) = false → ∀ a, budget j ≤ budget (g.jump j a)+1)
    (ok : ∀ j, packedOK g T limit (budget j) j = true) (j : Fin r) (hb : H ≤ budget j) :
    (((T.code j % T.radix^(H+1)/T.radix^H : ℕ) : ℚ) - (T.D : ℚ)^H*((T.shift : ℚ)+(T.debit : ℚ)*H)) /
      ((T.S : ℚ)*(T.D : ℚ)^H) =
      mean mass H (score (fun s a => sealedNext limit s (types a)) (fun s => stopNode limit s = true)
        (fun s a => payNode c s (types a)) boundary H (g.stock j)) := by
  let stop := fun j => stopNode limit (g.stock j)
  let links := T.links g
  let code := fun k => pack T.radix (H+1) (fun h => future T.D T.debit stop links T.reward T.terminal h k)
  let U := {T with code := code}
  have hmem (k : Fin r) (hs : stop k = false) (e : ℕ × Fin r) (he : e ∈ links k) : budget k ≤ budget e.2+1 := by
    change e ∈ List.ofFn (fun a => (T.weights a,g.jump k a)) at he
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp he
    exact hl k hs a
  have hrew (k : Fin r) : T.reward k ≤ T.D*T.S := by
    unfold reward
    rw [List.sum_ofFn,mul_comm T.D]
    apply Nat.mul_le_mul_left
    rw [← hw]
    exact sum_le_sum (fun a _ => by simpa using Nat.mul_le_mul_left (T.weights a) (hopen k a))
  have hwt (k : Fin r) : ((links k).map Prod.fst).sum ≤ T.D := by
    change ((List.ofFn fun a => (T.weights a,g.jump k a)).map Prod.fst).sum ≤ T.D
    rw [List.map_ofFn,List.sum_ofFn]
    exact hw.le
  have hread := read_checkpoint_budgeted T.radix T.D T.debit T.cap T.S stop links T.reward T.terminal T.code
    budget hD hdebit hcap hrew hwt hmem (fun j => of_decide_eq_true (ok j)) j H hb hradix
  have hU (k : Fin r) : U.packedOK g limit H k = true :=
    decide_eq_true (full_code_congr T.radix T.D T.debit H stop links T.reward T.terminal k)
  have hfull := packed_table_sound g U types limit H mass c boundary hD hS hw hmass hprob hj hterm hpay hdebit hcap hopen hradix hU j
  have hread' : (U.code j % U.radix^(H+1))/U.radix^H = future T.D T.debit stop links T.reward T.terminal H j := by
    change (code j % T.radix^(H+1))/T.radix^H = _
    apply read_top T.radix H (Nat.zero_le _ |>.trans_lt hradix)
    intro i hi
    have hl' : i ≤ H := by omega
    apply (future_le T.D T.debit T.cap T.S stop links T.reward T.terminal hdebit hcap hrew hwt i j).trans_lt
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right hD hl') (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl') _)).trans_lt hradix
  rw [hread',← hread] at hfull
  exact hfull

end BFAsymptotic.ExactNode.PackedTable
