import BFAsymptotic.PackedClock

namespace BFAsymptotic.PackedClock

private theorem pack_map_sum {A : Type*} (B h : ℕ) (xs : List A) (f : A → ℕ → ℕ) :
    pack B h (fun n => (xs.map fun x => f x n).sum) = (xs.map (fun x => pack B h (f x))).sum := by
  induction xs with
  | nil =>
    induction h with
    | zero => rfl
    | succ h ih =>
      change 0+B*pack B h (fun _ => 0) = 0
      have he : pack B h (fun _ => 0) = 0 := ih
      rw [he, mul_zero, add_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, pack_add, ih]

private theorem edge_congr_on {J : Type*} (l : List (ℕ × J)) (m : ℕ) (f g : J → ℕ)
    (h : ∀ p ∈ l, f p.2 ≡ g p.2 [MOD m]) :
    (l.map fun (w,j) => w*f j).sum ≡ (l.map fun (w,j) => w*g j).sum [MOD m] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w,j⟩ := p
    have hj := h (w,j) (List.mem_cons_self ..)
    exact (hj.mul_left w).add (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Different rows may carry different numbers of coefficients. An edge
out of an active row must provide all but the source's top coefficient.
No shortest-path theorem or promise by the generator is needed. -/
theorem checkpoint_congr_budgeted {J : Type*} (B D c : ℕ) (stop : J → Bool)
    (edge : J → List (ℕ × J)) (gain base code budget : J → ℕ)
    (links : ∀ j, stop j = false → ∀ e ∈ edge j, budget j ≤ budget e.2+1)
    (ok : ∀ j, code j ≡ rhs B D c (budget j) stop edge gain base code j [MOD B^(budget j+1)]) :
    ∀ n j, n ≤ budget j+1 →
      code j ≡ pack B n (fun h => future D c stop edge gain base h j) [MOD B^n] := by
  intro n
  induction n with
  | zero => intro j _; simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    intro j hn
    apply ((ok j).of_dvd (pow_dvd_pow B hn)).trans
    cases hstop : stop j with
    | true =>
      unfold rhs
      rw [if_pos hstop]
      have he (h : ℕ) : future D c stop edge gain base h j = D^h*(base j+c*h) := by
        cases h <;> simp [future, hstop]
      simp_rw [he]
      exact pack_shorten B (n+1) (budget j+1) hn _
    | false =>
      unfold rhs
      rw [if_neg (by rw [hstop]; decide), pack]
      have he (h : ℕ) : future D c stop edge gain base (h+1) j =
          gain j*D^h + ((edge j).map fun (w,k) => w*future D c stop edge gain base h k).sum := by simp [future,hstop]
      simp_rw [he]
      rw [pack_add,pack_scale,pack_map_sum]
      simp_rw [show ∀ p : ℕ × J, pack B n (fun i => p.1*future D c stop edge gain base i p.2) =
        p.1 * pack B n (fun i => future D c stop edge gain base i p.2) from fun p => pack_scale _ _ _ _]
      have hclock := (pack_shorten B n (budget j) (by omega) (fun h => D^h)).mul_left (gain j)
      have hrows := edge_congr_on (edge j) (B^n) code
        (fun k => pack B n (fun h => future D c stop edge gain base h k)) (fun e he =>
          ih e.2 (by have hh := links j hstop e he; omega))
      have hh := ((hclock.add hrows).mul_left' B).add_left (base j)
      rw [← pow_succ'] at hh
      exact hh

/-- The recovered digit agrees with the real recurrence at every
available depth of a row. Even padded proposals cannot change a digit:
only the independent upper bound of the true recurrence is used. -/
theorem read_checkpoint_budgeted {J : Type*} (B D c M A : ℕ) (stop : J → Bool)
    (edge : J → List (ℕ × J)) (gain base code budget : J → ℕ)
    (hD : 0 < D) (hc : c ≤ A) (hb : ∀ j, base j ≤ M)
    (hg : ∀ j, gain j ≤ D*A) (hm : ∀ j, ((edge j).map Prod.fst).sum ≤ D)
    (links : ∀ j, stop j = false → ∀ e ∈ edge j, budget j ≤ budget e.2+1)
    (ok : ∀ j, code j ≡ rhs B D c (budget j) stop edge gain base code j [MOD B^(budget j+1)])
    (j : J) (n : ℕ) (hn : n ≤ budget j) (hB : D^n*(M+A*n) < B) :
    (code j % B^(n+1))/B^n = future D c stop edge gain base n j := by
  have he := checkpoint_congr_budgeted B D c stop edge gain base code budget links ok (n+1) j (by omega)
  rw [Nat.ModEq] at he
  rw [he]
  apply read_top B n (Nat.zero_le _ |>.trans_lt hB)
  intro i hi
  have hj : i ≤ n := by omega
  apply (future_le D c M A stop edge gain base hc hb hg hm i j).trans_lt
  apply lt_of_le_of_lt _ hB
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hD hj) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)

end BFAsymptotic.PackedClock
