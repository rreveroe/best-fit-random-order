import BFAbsolute.Tail.GuardIntervals
import BFAbsolute.Tail.GuardLedger
import BFAbsolute.Tail.Intervals

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut

/-- A family in the projected clock has distinct paying original arrivals,
except possibly the one interval crossing the common monotone threshold. -/
theorem paid_family {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    {p : ℕ → ℕ → Prop} {n lo Y : ℕ} (t : ℕ → ℕ) (H : ℕ → ℝ) (u : ℝ)
    (ht : ∀ a b, a < b → b ≤ n → t a < t b) (hH : Monotone H)
    (hpack : IntervalPack p n lo Y)
    (hlocal : ∀ a b, lo ≤ a → a ≤ b → b < n → p a b →
      (H a ≤ u ∧ u < H b) ∨ ∃ j : Fin I.n, t a ≤ j.val ∧ j.val ≤ t b ∧ Pays I π r j) :
    ∃ S : Finset (Fin I.n), (∀ j ∈ S, t lo ≤ j.val ∧ Pays I π r j) ∧
      Y ≤ S.card + 1 ∧ (u < H lo → Y ≤ S.card) := by
  classical
  induction hpack with
  | empty l => exact ⟨∅, by simp, by simp, by simp⟩
  | @cons l a b m hla hab hbn hp _ ih =>
    obtain ⟨S, hS, hc, hsharp⟩ := ih (fun a' b' ha' hab' hb' hp' =>
      hlocal a' b' (by omega) hab' hb' hp')
    have hlift (a' b' : ℕ) (h' : a' ≤ b') (hn' : b' ≤ n) : t a' ≤ t b' := by
      rcases lt_or_eq_of_le h' with h' | rfl
      · exact (ht a' b' h' hn').le
      · exact le_rfl
    have hbefore : t l ≤ t (b + 1) := hlift _ _ (by omega) (by omega)
    rcases hlocal a b hla hab hbn hp with hg | ⟨j, hja, hjb, hpay⟩
    · have hcross : u < H (b + 1) := hg.2.trans_le (hH (Nat.le_succ _))
      exact ⟨S, fun i hi => ⟨hbefore.trans (hS i hi).1, (hS i hi).2⟩,
        Nat.succ_le_succ (hsharp hcross), fun h => (not_lt_of_ge hg.1 (h.trans_le (hH hla))).elim⟩
    · have hj : j ∉ S := fun h => (not_lt_of_ge hjb)
        ((ht b (b + 1) (Nat.lt_succ_self _) (by omega)).trans_le (hS j h).1)
      -- In fact `j.val ≤ t b < t (b+1) ≤ i.val` for each remaining payment `i`.
      refine ⟨insert j S, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨(hlift _ _ hla (by omega)).trans hja, hpay⟩
        · exact ⟨hbefore.trans (hS i hi).1, (hS i hi).2⟩
      · rw [Finset.card_insert_of_notMem hj]
        omega
      · intro hl
        rw [Finset.card_insert_of_notMem hj]
        exact Nat.succ_le_succ (hsharp (hl.trans_le (hH (by omega))))

theorem pays_of_original {I : Instance} {π : Order I} {r : Option (Fin I.n)} {j : Fin I.n}
    (h : Pays I π r j) : GuardLedger.Pays I π r j := by
  rcases h with ⟨hcut, hcore, hold, hr | hlarge⟩ | ⟨_, hcore, hnew, hfull⟩
  · exact GuardLedger.OldCore.pays_of_not_reserved ⟨hcut, hold, hcore⟩ hr
  · exact GuardLedger.OldCore.pays_of_large ⟨hcut, hold, hcore⟩ hlarge r
  · exact Or.inr ⟨hnew, hcore, hfull⟩

end BFAbsolute.Tail
