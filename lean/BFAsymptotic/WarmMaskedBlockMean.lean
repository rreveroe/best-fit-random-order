import BFAsymptotic.WarmMaskedClock

namespace BFAsymptotic.WarmSampling
open WarmClock
open scoped Classical

noncomputable section

theorem average_uniform_word_product {A : Type*} [Fintype A] [Nonempty A] (n k : ℕ)
    (f : (Fin n → A) × (Fin k → A) → ℝ) :
    (uniformLaw ((Fin n → A) × (Fin k → A))).average f =
      ((uniformLaw A).iid n).average (fun w => ((uniformLaw A).iid k).average (fun pad => f (w,pad))) := by
  simp_rw [mean_word_eq_iid]
  simp only [mean,CycleLaw.average,uniformLaw,tsum_fintype,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro pad _
  ring

/-- Instantiate the numbered-interface law using a predictable selector.
Only the `PredictableTrials.observe` output is padded; the statistic C
is taken from the unpadded word. The reindexing is fixed in advance. -/
theorem ss_calendar_observe {H A : Type*} [Fintype A] [Nonempty A] (size : A → ℝ)
    (reserved : A → Prop) (hs : ∀ a, 0 < size a ∧ size a ≤ 1/2)
    {n k g N : ℕ} (hg : 0 < g) (C : (Fin n → A) → ℕ) (hc : ∀ x, C x/g-1 ≤ N)
    (e : (Fin k → A) ≃ (Fin (N+1) → Fin g → A × A))
    (want : H → Bool) (update : H → A → H) (history : H) :
    let p := uniformLaw A
    let q := uniformLaw ((Fin n → A) × (Fin k → A))
    let gained (x : (Fin n → A) × (Fin k → A)) := realizedInterfaces g (C x.1)
      (numberedMatch size reserved (e (PredictableTrials.observe want update history n k x.1 x.2)))
    ssKappa size reserved*((p.iid n).average (fun x => (C x:ℝ))) ≤
      q.average gained + 2*(g:ℝ)+25*N*Real.sqrt (g:ℝ) := by
  dsimp only
  let p := uniformLaw A
  let q := uniformLaw ((Fin n → A) × (Fin k → A))
  let record (x : (Fin n → A) × (Fin k → A)) :=
    e (PredictableTrials.observe want update history n k x.1 x.2)
  have hrecord (f : (Fin (N+1) → Fin g → A × A) → ℝ) : q.average (fun x => f (record x)) = mean f := by
    have hf : ∃ M, ∀ x : Fin k → A, |f (e x)| ≤ M := by
      exact ⟨∑ x : Fin k → A, |f (e x)|,fun x => Finset.single_le_sum (fun y _ => abs_nonneg (f (e y))) (Finset.mem_univ x)⟩
    obtain ⟨M,hM⟩ := hf
    rw [average_uniform_word_product]
    change (p.iid n).average (fun w => (p.iid k).average (fun pad => f (e (PredictableTrials.observe want update history n k w pad)))) = _
    rw [PredictableTrials.average_observe p want update history n k _ M hM,mean_word_eq_iid]
    exact mean_comp e f
  have hq : q.average (fun x => (C x.1:ℝ)) = (p.iid n).average (fun x => (C x:ℝ)) := by
    rw [average_uniform_word_product]
    simp only [CycleLaw.average_const,p]
  have h := ss_calendar_from_record_law q size reserved hs hg (C ∘ Prod.fst) (fun x => hc x.1) record hrecord
  rw [show (fun x : (Fin n → A) × (Fin k → A) => ((C ∘ Prod.fst) x:ℝ)) = fun x => (C x.1:ℝ) from rfl,hq] at h
  exact h

end
end BFAsymptotic.WarmSampling
