import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace BFAsymptotic.PackedClock
open Finset

/-- Low coefficient first. This structure recursion is also the kernel
checker for the common time weights and the terminal rows. -/
def pack (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, a => a 0+B*pack B n (fun j => a (j+1))

theorem pack_add (B n : ℕ) (f g : ℕ → ℕ) :
    pack B n (fun i => f i+g i) = pack B n f+pack B n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

theorem pack_scale (B n c : ℕ) (f : ℕ → ℕ) : pack B n (fun i => c*f i) = c*pack B n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

private theorem pack_zero (B n : ℕ) : pack B n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [pack,ih]

theorem pack_sum {A : Type*} (B n : ℕ) (s : Finset A) (f : A → ℕ → ℕ) :
    pack B n (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, pack B n (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pack_zero B n
  | insert a s ha ih => simp only [sum_insert ha,pack_add,ih]

theorem pack_extend (B n : ℕ) (f : ℕ → ℕ) : pack B (n+1) f = pack B n f + B^n*f n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    change f 0 + B*pack B (n+1) (fun i => f (i+1)) =
      (f 0+B*pack B n (fun i => f (i+1)))+B^(n+1)*f (n+1)
    rw [ih (fun i => f (i+1)),pow_succ]
    ring

/-- Shortening a checkpoint forgets only the high coefficients. No
assumption about carries in the proposed checkpoint is used. -/
theorem pack_shorten (B : ℕ) (h H : ℕ) (hh : h ≤ H) (f : ℕ → ℕ) :
    pack B H f ≡ pack B h f [MOD B^h] := by
  induction H with
  | zero =>
    have he : h = 0 := by omega
    subst h
    exact .rfl
  | succ H ih =>
    by_cases he : h = H+1
    · subst h; exact .rfl
    · have hp : h ≤ H := by omega
      rw [pack_extend]
      have hd : B^h ∣ B^H*f H := dvd_mul_of_dvd_left (pow_dvd_pow B hp) _
      have hb := (Nat.modEq_zero_iff_dvd.mpr hd).add_left (pack B H f)
      rw [add_zero] at hb
      exact hb.trans (ih hp)

/-- If genuine coefficients lie below the base, their packed number
lies below the next power. This is a bound on the mathematical
recurrence, not a promise by a generator. -/
theorem pack_lt_pow (B : ℕ) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    pack B n f < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_extend,pow_succ]
    have hlow := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hh := (Nat.add_lt_add_right hlow (B^n*f n)).trans_le
      (show B^n+B^n*f n ≤ B^n*B from by
        have he : B^n+B^n*f n = B^n*(1+f n) := by ring
        rw [he]
        exact Nat.mul_le_mul_left (B^n) (show 1+f n ≤ B by have := hf n (Nat.lt_succ_self _); omega))
    exact hh

/-- Dividing the bounded packed integer by the last place value reads
exactly its last digit. -/
theorem read_top (B h : ℕ) (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < h+1, f i < B) :
    (pack B (h+1) f % B^(h+1))/B^h = f h := by
  have hn := pack_lt_pow B (h+1) f hf
  rw [Nat.mod_eq_of_lt hn,pack_extend,Nat.add_mul_div_left _ _ (pow_pos hB _),
    Nat.div_eq_of_lt (pack_lt_pow B h f (fun i hi => hf i (by omega))),zero_add]

/-- The unsigned recurrence after adding a constant offset and the
maximum possible remaining time debit. -/
def future {J : Type*} (D c : ℕ) (stop : J → Bool) (edge : J → List (ℕ × J))
    (gain base : J → ℕ) : ℕ → J → ℕ
  | 0, j => base j
  | h+1, j =>
    if stop j then D^(h+1)*(base j+c*(h+1))
    else gain j*D^h + ((edge j).map fun (w,k) => w * future D c stop edge gain base h k).sum

private theorem pack_list_sum {A : Type*} (B h : ℕ) (l : List A) (f : A → ℕ → ℕ) :
    pack B h (fun n => (l.map fun a => f a n).sum) = (l.map (fun a => pack B h (f a))).sum := by
  induction l with
  | nil => simpa using pack_zero B h
  | cons a l ih => simp only [List.map_cons,List.sum_cons,pack_add,ih]

private theorem edge_mod {J : Type*} (l : List (ℕ × J)) (n : ℕ) (f g : J → ℕ)
    (h : ∀ j, f j ≡ g j [MOD n]) :
    (l.map fun (w,j) => w*f j).sum ≡ (l.map fun (w,j) => w*g j).sum [MOD n] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨w,j⟩ := a
    simp only [List.map_cons,List.sum_cons]
    exact ((h j).mul_left w).add ih

/-- One packed residual per row suffices. The equation is intentionally
modular: a proposal cannot manufacture the high digit by introducing
carries, because it is congruent to the independently bounded recurrence. -/
def rhs {J : Type*} (B D c H : ℕ) (stop : J → Bool) (edge : J → List (ℕ × J))
    (gain base code : J → ℕ) (j : J) : ℕ :=
  if stop j then pack B (H+1) (fun h => D^h*(base j+c*h))
  else base j+B*(gain j*pack B H (fun h => D^h)+((edge j).map fun (w,k) => w*code k).sum)

theorem checkpoint_congr {J : Type*} (B D c H : ℕ) (stop : J → Bool) (edge : J → List (ℕ × J))
    (gain base code : J → ℕ)
    (ok : ∀ j, code j ≡ rhs B D c H stop edge gain base code j [MOD B^(H+1)]) :
    ∀ n ≤ H+1, ∀ j, code j ≡ pack B n (fun h => future D c stop edge gain base h j) [MOD B^n] := by
  intro n
  induction n with
  | zero => intro _ j; simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    intro hn j
    have hpow : B^(n+1) ∣ B^(H+1) := pow_dvd_pow B hn
    apply ((ok j).of_dvd hpow).trans
    cases hstop : stop j with
    | true =>
      unfold rhs
      rw [if_pos hstop]
      have he (h : ℕ) : future D c stop edge gain base h j = D^h*(base j+c*h) := by
        cases h <;> simp [future,hstop]
      simp_rw [he]
      exact pack_shorten B (n+1) (H+1) hn _
    | false =>
      unfold rhs
      rw [if_neg (by rw [hstop]; decide),pack]
      have he (h : ℕ) : future D c stop edge gain base (h+1) j =
          gain j*D^h + ((edge j).map fun (w,k) => w*future D c stop edge gain base h k).sum := by simp [future,hstop]
      simp_rw [he]
      rw [pack_add,pack_scale,pack_list_sum]
      simp_rw [show ∀ p : ℕ × J, pack B n (fun i => p.1*future D c stop edge gain base i p.2) =
        p.1 * pack B n (fun i => future D c stop edge gain base i p.2) from fun p => pack_scale _ _ _ _]
      have h1 := (pack_shorten B n H (by omega) (fun h => D^h)).mul_left (gain j)
      have h2 := edge_mod (edge j) (B^n) code _ (ih (by omega))
      have hm := ((h1.add h2).mul_left' B).add_left (base j)
      rw [← pow_succ'] at hm
      exact hm

private theorem edge_sum_le {J : Type*} (l : List (ℕ × J)) (D : ℕ) (F : J → ℕ) (hF : ∀ j, F j ≤ D) :
    (l.map fun (w,j) => w*F j).sum ≤ (l.map Prod.fst).sum*D := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨w,j⟩ := a
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hF j)) ih

/-- Analytic digit bound for the true unsigned recurrence. -/
theorem future_le {J : Type*} (D c M A : ℕ) (stop : J → Bool) (edge : J → List (ℕ × J))
    (gain base : J → ℕ) (hc : c ≤ A) (hb : ∀ j, base j ≤ M)
    (hg : ∀ j, gain j ≤ D*A) (hm : ∀ j, ((edge j).map Prod.fst).sum ≤ D) :
    ∀ h j, future D c stop edge gain base h j ≤ D^h*(M+A*h) := by
  intro h
  induction h with
  | zero => intro j; simpa [future] using hb j
  | succ h ih =>
    intro j
    cases hs : stop j with
    | true =>
      simp only [future,hs,if_true]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (hb j) (Nat.mul_le_mul_right _ hc))
    | false =>
      simp only [future,hs]
      calc
        _ ≤ D*A*D^h + ((edge j).map Prod.fst).sum*(D^h*(M+A*h)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (hg j)) (edge_sum_le _ _ _ ih)
        _ ≤ D*A*D^h + D*(D^h*(M+A*h)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hm j)) _
        _ = D^(h+1)*(M+A*(h+1)) := by rw [pow_succ]; ring

/-- An independently bounded genuine polynomial is determined by the
certified residual. Recover its last coefficient at the original horizon. -/
theorem read_checkpoint {J : Type*} (B D c H M A : ℕ) (stop : J → Bool) (edge : J → List (ℕ × J))
    (gain base code : J → ℕ) (hD : 0 < D) (hc : c ≤ A) (hb : ∀ j, base j ≤ M)
    (hg : ∀ j, gain j ≤ D*A) (hm : ∀ j, ((edge j).map Prod.fst).sum ≤ D)
    (hB : D^H*(M+A*H) < B)
    (ok : ∀ j, code j ≡ rhs B D c H stop edge gain base code j [MOD B^(H+1)]) (j : J) :
    (code j % B^(H+1))/B^H = future D c stop edge gain base H j := by
  have he := checkpoint_congr B D c H stop edge gain base code ok (H+1) le_rfl j
  rw [Nat.ModEq] at he
  rw [he]
  apply read_top B H (Nat.zero_le _ |>.trans_lt hB)
  intro i hi
  have hj : i ≤ H := by omega
  apply (future_le D c M A stop edge gain base hc hb hg hm i j).trans_lt
  apply lt_of_le_of_lt _ hB
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hD hj) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)

end BFAsymptotic.PackedClock
