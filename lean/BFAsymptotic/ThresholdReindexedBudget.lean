import BFAsymptotic.ThresholdMaskedBlockBudget

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- The same fixed-mask comparison with any enumeration of the actual
wide stock. Conjugating its relative permutation changes no fiber law. -/
theorem reindexed_high_block_budget {Ω : Type*} [Fintype Ω] (I : Instance) (W : Finset (Label I))
    (k hu : ℕ) (stock : Fin k ↪ Label I) (e : Ω ≃ Equiv.Perm (Fin k))
    (lo hi : ℝ) (s : State) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1)
    (D : BandCalendar k hu) (tail : List ℝ)
    (hgap : ∀ i, ∀ x ∈ D.gaps i, x ≤ lo) (htail : ∀ x ∈ tail, x ≤ lo)
    (hband : ∀ j, 0 < D.band j ∧ D.band j ≤ 1)
    (hstock : ∀ i, stock i ∈ W) (hstockwide : ∀ i, hi < I.size (stock i))
    (word : Ω → List ℝ)
    (hword : ∀ π, word π = D.expanded (I.size ∘ stock) (e π) (k+hu)++tail)
    (hpos : ∀ π, ∀ x ∈ word π, 0 < x)
    (survives : ∀ π, ∃ p : Fin s.length, (lo ≤ 1-s.get p ∧ 1-s.get p ≤ hi) ∧
      ∀ i : Fin (word π).length, blockDest s (word π) i ≠ p.val) :
    mean (fun π => (((runFrom s (word π)).length-s.length:ℕ):ℝ)) ≤
      (13/10:ℝ)*restrictedCost I W+2*(hu:ℝ)+272*(1+(k:ℝ)^(7/8:ℝ)) := by
  by_cases hk : 0 < k
  · let J := substockInstance I hk stock
    have hJ : (restrictedCost J Finset.univ:ℝ) ≤ restrictedCost I (W) := by
      exact_mod_cast substock_restricted_le I hk stock _ hstock
    have hx (π : Order J) : ∀ x ∈ D.expanded J.size π (J.n+hu) ++ tail, 0 < x := by
      have h := hpos (e.symm π)
      rw [hword,show e (e.symm π) = π from e.apply_symm_apply π] at h
      exact h
    have hsurv (π : Order J) : ∃ p : Fin s.length, (lo ≤ 1-s.get p ∧ 1-s.get p ≤ hi) ∧
        ∀ i : Fin (D.expanded J.size π (J.n+hu)++tail).length,
          blockDest s (D.expanded J.size π (J.n+hu)++tail) i ≠ p.val := by
      have h := survives (e.symm π)
      rw [hword,show e (e.symm π) = π from e.apply_symm_apply π] at h
      exact h
    have h := D.expanded_high_warm_mean J s lo hi tail hs hstockwide hband hgap htail hx hsurv
    let f (π : Order J) := (((runFrom s (D.expanded J.size π (J.n+hu)++tail)).length-s.length:ℕ):ℝ)
    have he : (fun π => (((runFrom s (word π)).length-s.length:ℕ):ℝ)) = fun π => f (e π) := by
      funext π
      rw [hword]
      rfl
    rw [he,mean_comp e]
    change mean f ≤ _
    have h0 : mean f ≤ (13/10:ℝ)*restrictedCost J Finset.univ+2*(hu:ℝ)+272*(1+(k:ℝ)^(7/8:ℝ)) := h
    change mean f ≤ (13/10:ℝ)*restrictedCost I (W)+2*(hu:ℝ)+272*(1+(k:ℝ)^(7/8:ℝ))
    linarith only [h0,hJ]
  · have h0 : k = 0 := by omega
    have hb (π : Ω) :
        (runFrom s (word π)).length-s.length ≤ hu := by
      obtain ⟨p,hp,hp'⟩ := survives π
      let w := e π
      let size := I.size ∘ stock
      -- The empty branch can instead bound each of the hu kept moves
      -- directly; its gaps and tail do not open any box.
      have hpw : word π = D.expanded size w (k+hu)++tail := hword π
      have hsurv : ∀ i : Fin (D.expanded size w (k+hu)++tail).length,
          blockDest s (D.expanded size w (k+hu)++tail) i ≠ p.val := by rwa [hpw] at hp'
      have hx : ∀ x ∈ D.expanded size w (k+hu)++tail, 0 < x := by
        have h := hpos π
        rwa [hpw] at h
      obtain ⟨hg',ht'⟩ := D.high_calendar_shield s size w tail lo hi p hp hx hgap htail hsurv
      have htail' := (BandCalendar.erase_gap ht' _ (wide_same hi _)).length_eq
      rw [D.physical_eq_expanded] at htail'
      rw [hpw,runFrom_append,htail']
      rw [← D.physical_eq_expanded]
      have hh (n : ℕ) (hn : n ≤ k+hu) : (D.physicalBeforeGap s size w n).length ≤ s.length+n := by
        induction n with
        | zero => simp [BandCalendar.physicalBeforeGap]
        | succ n ih =>
          have hn' := Nat.lt_of_succ_le hn
          rw [BandCalendar.physicalBeforeGap,dif_pos hn']
          have ha := (BandCalendar.erase_gap (hg' ⟨n,hn'⟩) _ (wide_same hi _)).length_eq
          have hb (z : State) (x : ℝ) : (step z x).length ≤ z.length+1 := by cases h : target z x <;> simp [step,h]
          have h := hb (runFrom (D.physicalBeforeGap s size w n) (D.gaps ⟨n,hn'⟩)) (D.physicalItem size w ⟨n,hn'⟩)
          rw [ha] at h
          exact h.trans (Nat.add_le_add_right (ih hn'.le) _)
      have h := hh (k+hu) le_rfl
      change (D.physicalBeforeGap s size w (k+hu)).length-s.length ≤ hu
      omega
    letI : Nonempty Ω := ⟨e.symm (Equiv.refl _)⟩
    have h := mean_mono (g := fun _ => (hu:ℝ)) (fun π => show (((runFrom s (word π)).length-s.length:ℕ):ℝ) ≤ (hu:ℝ) from by exact_mod_cast hb π)
    rw [mean_const] at h
    have h₁ : 0 ≤ (restrictedCost I (W):ℝ) := by positivity
    have h₂ : 0 ≤ 272*(1+(k:ℝ)^(7/8:ℝ)) := by positivity
    linarith only [h,h₁,h₂,Nat.cast_nonneg (α:=ℝ) hu]


end
end BFAsymptotic
