import BFAsymptotic.WarmMaskedRecordRanks
import BFAsymptotic.WarmCompletedOrder
import BFAsymptotic.WarmChronologicalGroups
import BFAsymptotic.WarmSSClockEmbedding

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling WarmTrials
open scoped Classical

noncomputable section
variable {A : Type*}

private def groupEpoch {I : Input A} {start stop N g : ℕ} (q : Fin (N+1))
    (h : (q.val+1)*g ≤ (blockCompletions I start stop).card) (j : Fin g) : Fin (blockCompletions I start stop).card :=
  ⟨q.val*g+j.val,(by rw [Nat.add_mul,one_mul]; omega : q.val*g+j.val < (q.val+1)*g) |>.trans_le h⟩

def demandCoord (g : ℕ) (i : Fin (2*g)) : Fin g × Fin 2 :=
  (finSumFinEquiv.symm ((finCongr (two_mul g)) i)).elim (fun j => (j,0)) (fun j => (j,1))

private theorem demandCoord_inj (g : ℕ) : Function.Injective (demandCoord g) := by
  intro i j h
  let e := (finCongr (two_mul g)).trans (finSumFinEquiv (m := g) (n := g)).symm
  change ((e i).elim (fun j => (j,0)) (fun j => (j,1)) : Fin g × Fin 2) =
    (e j).elim (fun j => (j,0)) (fun j => (j,1)) at h
  apply e.injective
  generalize e i = a at h ⊢
  generalize e j = b at h ⊢
  cases a <;> cases b <;> simp_all

private theorem flatten_chrono {B : Type*} {g : ℕ} (v : Fin g → B × B) (i : Fin (2*g)) :
    flattenGroup B g v i = if (demandCoord g i).2 = 0 then (v (demandCoord g i).1).1 else (v (demandCoord g i).1).2 := by
  let d := finSumFinEquiv.symm ((finCongr (two_mul g)) i)
  change d.elim (fun j => (v j).1) (fun j => (v j).2) =
    if (d.elim (fun j => (j,0)) (fun j => (j,1)) : Fin g × Fin 2).2 = 0 then
      (v (d.elim (fun j => (j,0)) (fun j => (j,1)) : Fin g × Fin 2).1).1 else
      (v (d.elim (fun j => (j,0)) (fun j => (j,1)) : Fin g × Fin 2).1).2
  cases d <;> simp

/-- Actual reification for a fully completed adjacent interface. The
values fed to Hall are the observer's values at predetermined numbered
coordinates, but every coordinate in this interface is certified real. -/
theorem CausalPolicy.actual_numbered_ss_interface {m u s g N : ℕ} (P : CausalPolicy A m u) (initial : State)
    (size : A → ℝ) (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1)
    (start stop : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A)
    (fallback : Small size) (w : Fin s → Small size) (pad : Fin (((N+1)*g)*2) → Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    (hin : ∀ j, start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < stop)
    (j : Fin N) :
    let I := P.run initial size (patch size pos base w)
    let C := (blockCompletions I start stop).card
    (j.val+2)*g ≤ C →
    let observed := PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s _ w pad
    let records := chronologicalGroups (Small size) N g observed
    ∃ S : SSObservedInterface I (fun a : Small size => a.val) start stop g,
      S.supplyWord = records j.castSucc ∧ S.requestWord = flattenGroup (Small size) g (records j.succ) ∧
      (∀ l, (blockCompletions I start (S.births l).val).card = j.val*g+l.val) ∧
      (∀ i, (recordedBefore I start (S.requests i).val).card = 2*((j.val+1)*g+(demandCoord g i).1.val)+(demandCoord g i).2.val) ∧
      (∀ i, start ≤ (S.requests i).val ∧ (S.requests i).val < stop) := by
  dsimp only
  intro hj
  let I := P.run initial size (patch size pos base w)
  let C := (blockCompletions I start stop).card
  let birth := completedClock I start stop
  let obs := PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s _ w pad
  let regs := chronologicalGroups (Small size) N g obs
  have hl := P.run_legal initial size (patch size pos base w) hI hA
  let comp (i : Fin C) : PairCompletion I start (birth i) := Classical.choice (completedClock_inside I start stop i).2
  let trials (i : Fin C) : EpochTrials (comp i) := Classical.choice (actual_epoch_trials hl (comp i))
  let tc (i : Fin C) (side : Fin 2) : Clock I := if side = 0 then (trials i).firstTrial else (trials i).secondTrial
  have htc (i : Fin C) : tc i 0 < tc i 1 := by simpa [tc] using (trials i).trial_order
  have htcle (i : Fin C) (side : Fin 2) : tc i side ≤ birth i := by
    have h₀ : (trials i).firstTrial ≤ birth i := ((trials i).firstEarliest (comp i).first (trials i).seedAt
      ⟨(comp i).firstLabel,(comp i).opened.1⟩).trans (comp i).ordered.le
    have h₁ := (trials i).secondEarliest (birth i) (trials i).openerBeforePair ⟨(comp i).secondLabel,(comp i).smallSecond⟩
    by_cases h : side = 0
    · simpa [tc,h] using h₀
    · simpa [tc,h] using h₁
  have htclater {i l : Fin C} (h : i < l) (q : Fin 2) : birth i < tc l q := by
    obtain ⟨h₀,h₁⟩ := (trials l).after_prior_completion (birth i) (birth.strictMono h) (completedClock_inside I start stop i).2
    by_cases hq : q = 0
    · simpa [tc,hq] using h₀
    · simpa [tc,hq] using h₁
  have htcinj : Function.Injective (fun q : Fin C × Fin 2 => tc q.1 q.2) := by
    rintro ⟨i,p⟩ ⟨l,q⟩ he
    rcases lt_trichotomy i l with hh | rfl | hh
    · exact False.elim ((ne_of_lt ((htcle i p).trans_lt (htclater hh q))) he)
    · have hpq : p = q := by
        fin_cases p <;> fin_cases q
        · rfl
        · exact False.elim ((ne_of_lt (htc i)) he)
        · exact False.elim ((ne_of_lt (htc i)) he.symm)
        · rfl
      exact Prod.ext rfl hpq
    · exact False.elim ((ne_of_lt ((htcle l q).trans_lt (htclater hh p))) he.symm)
  have hmatch (q : Fin (N+1)) (hq : (q.val+1)*g ≤ C) (l : Fin g) (side : Fin 2) :
      SmallAt I (tc (groupEpoch q hq l) side) (obs (groupCoordinate N g ((q,l),side))).val := by
    let a := groupEpoch q hq l
    let b := trials a
    have hmem := b.mem_real_records stop (completedClock_inside I start stop a).1
    have hrank := b.real_record_ranks hl
    rw [completedClock_rank I start stop a] at hrank
    apply P.masked_record_at_clock initial size start stop pos hm base fallback w pad hmask hin
    · fin_cases side
      · simpa [tc,a,b] using hmem.1
      · simpa [tc,a,b] using hmem.2
    · rw [groupCoordinate_val]
      fin_cases side
      · simpa [tc,a,b,groupEpoch] using hrank.1.symm
      · simpa [tc,a,b,groupEpoch] using hrank.2.symm
  have hprev : (j.castSucc.val+1)*g ≤ C := (Nat.mul_le_mul_right g (by simp)).trans hj
  have hnext : (j.succ.val+1)*g ≤ C := hj
  let prev (l : Fin g) := groupEpoch j.castSucc hprev l
  let next (l : Fin g) := groupEpoch j.succ hnext l
  have hp (l k : Fin g) : prev l < next k := by
    change j.val*g+l.val < (j.val+1)*g+k.val
    rw [Nat.add_mul,one_mul]
    omega
  let S : SSObservedInterface I (fun a : Small size => a.val) start stop g := {
    births := ⟨fun l => birth (prev l),fun l k h => Fin.ext (by
      have he : j.val*g+l.val = j.val*g+k.val := congrArg Fin.val (birth.injective h)
      omega)⟩
    requests := ⟨fun k => tc (next (demandCoord g k).1) (demandCoord g k).2,fun l k h => by
      have he := htcinj (a₁ := (next (demandCoord g l).1,(demandCoord g l).2))
        (a₂ := (next (demandCoord g k).1,(demandCoord g k).2)) h
      apply demandCoord_inj g
      refine Prod.ext (Fin.ext ?_) (congrArg (fun q : Fin C × Fin 2 => q.2) he)
      have hh : (j.val+1)*g+(demandCoord g l).1.val = (j.val+1)*g+(demandCoord g k).1.val := congrArg (fun q : Fin C × Fin 2 => q.1.val) he
      omega⟩
    later := fun l k => htclater (hp l (demandCoord g k).1) (demandCoord g k).2
    inside := fun l => (completedClock_inside I start stop (prev l)).1
    left := fun l => comp (prev l)
    trials := fun l => trials (prev l)
    supplyWord := regs j.castSucc
    requestWord := flattenGroup (Small size) g (regs j.succ)
    first := fun l => by simpa only [regs,chronologicalGroups_first,tc,if_pos rfl] using hmatch j.castSucc hprev l 0
    second := fun l => by simpa only [regs,chronologicalGroups_second,tc,if_neg (show (1:Fin 2) ≠ 0 by decide)] using hmatch j.castSucc hprev l 1
    visit := fun k => by
      rw [flatten_chrono]
      let q := demandCoord g k
      change SmallAt I (tc (next q.1) q.2) ((if q.2 = 0 then (regs j.succ q.1).1 else (regs j.succ q.1).2).val)
      have H := hmatch j.succ hnext q.1 q.2
      by_cases hp : q.2 = 0
      · rw [if_pos hp, hp]
        simpa only [hp,regs,chronologicalGroups_first] using H
      · have hp' : q.2 = 1 := by rcases Fin.eq_zero_or_eq_succ q.2 with h | ⟨a,h⟩; exact (hp h).elim; exact h.trans (congrArg Fin.succ (Fin.eq_zero a))
        rw [if_neg hp, hp']
        simpa only [hp',regs,chronologicalGroups_second] using H }
  refine ⟨S,rfl,rfl,fun l => completedClock_rank I start stop (prev l),?_,?_⟩
  · intro i
    let q := demandCoord g i
    let a := next q.1
    have hr := (trials a).real_record_ranks hl
    rw [completedClock_rank I start stop a] at hr
    change (recordedBefore I start (tc a q.2).val).card = 2*a.val+q.2.val
    have hv (v : Fin 2) : v = 0 ∨ v = 1 := by fin_cases v <;> decide
    rcases hv q.2 with he | he
    · simpa [tc,he] using hr.1
    · simpa [tc,he] using hr.2
  · intro i
    let q := demandCoord g i
    let a := next q.1
    have hm := (trials a).mem_real_records stop (completedClock_inside I start stop a).1
    have hh : tc a q.2 ∈ trialClocks I start stop := by
      unfold tc
      split
      · exact hm.1
      · exact hm.2
    exact ⟨((mem_trialClocks _ _ _ _).mp hh).1,((mem_trialClocks _ _ _ _).mp hh).2.1⟩

end
end BFAsymptotic.WarmClock
