import BFAsymptotic.WarmVirtualBlockScore

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section

private theorem observe_map_small {A B : Type*} (f : B → A) (want : List A → Bool) (h : List B)
    (n k : ℕ) (w : Fin n → B) (pad : Fin k → B) :
    PredictableTrials.observe want (fun l a => l++[a]) (h.map f) n k (f ∘ w) (f ∘ pad) =
      f ∘ PredictableTrials.observe (fun l => want (l.map f)) (fun l a => l++[a]) h n k w pad := by
  induction n generalizing h k with
  | zero => simp only [PredictableTrials.observe]
  | succ n ih =>
    cases k with
    | zero => simp only [PredictableTrials.observe]
    | succ k =>
      rw [PredictableTrials.observe,PredictableTrials.observe]
      by_cases ht : want (h.map f) = true
      · simp only [ht,if_true,Function.comp_apply]
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.cons_succ]
          have h' := congrFun (ih (h++[w 0]) k (Fin.tail w) (Fin.tail pad)) j
          simpa only [List.map_append,List.map_cons,List.map_nil,Function.comp_apply] using h'
      · simp only [if_neg ht]
        have h' := ih (h++[w 0]) (k+1) (Fin.tail w) pad
        simpa only [List.map_append,List.map_cons,List.map_nil,Function.comp_apply] using h'

private theorem chronologicalGroups_map {A B : Type*} (f : B → A) (N g : ℕ)
    (w : Fin (((N+1)*g)*2) → B) (i : Fin (N+1)) (j : Fin g) :
    chronologicalGroups A N g (f ∘ w) i j = Prod.map f f (chronologicalGroups B N g w i j) := by
  apply Prod.ext <;> simp

private theorem flattenGroup_map {A B : Type*} (f : B → A) (g : ℕ) (v : Fin g → B × B) (i : Fin (2*g)) :
    flattenGroup A g (fun j => Prod.map f f (v j)) i = f (flattenGroup B g v i) := by
  let d := finSumFinEquiv.symm ((finCongr (two_mul g)) i)
  change d.elim (fun j => f (v j).1) (fun j => f (v j).2) = f (d.elim (fun j => (v j).1) (fun j => (v j).2))
  cases d <;> rfl

private theorem ssMatch_map {A B : Type*} (f : B → A) (size : A → ℝ) (reserved : A → Prop)
    {g : ℕ} (w : Fin g → B × B) (v : Fin (2*g) → B) :
    ssMatch size reserved (fun j => Prod.map f f (w j)) (f ∘ v) =
    ssMatch (size ∘ f) (reserved ∘ f) w v := rfl

/-- Fixed-mask IID comparison on a finite small stock `B` mapped to
the original input labels. In particular `B` may be the small part of
the block's uniform residual stock, while labels from the revealed
history remain in the original policy alphabet `A`. -/
theorem CausalPolicy.masked_residual_virtual_score_mean {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {m u s g : ℕ} (P : CausalPolicy A m u) (initial : State) (size : A → ℝ)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1)
    (start stop : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A) (stock : B → Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    (hin : ∀ j, start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < stop)
    (reserved : Finset A) (hg : 0 < g) :
    let p := (uniformLaw B).iid s
    let I (w : Fin s → B) := P.run initial size (patch size pos base (stock ∘ w))
    ssKappa (fun a => size (stock a).val) (fun a => (stock a).val ∈ reserved) *
      p.average (fun w => ((blockCompletions (I w) start stop).card:ℝ)) ≤
      p.average (fun w => (virtualBlockScore (I w) start stop reserved:ℝ))+2*(g:ℝ)+25*(s/g:ℕ)*Real.sqrt (g:ℝ) := by
  let N := s/g
  let k := ((N+1)*g)*2
  let p := (uniformLaw B).iid s
  let q := uniformLaw ((Fin s → B) × (Fin k → B))
  let I (w : Fin s → B) := P.run initial size (patch size pos base (stock ∘ w))
  let C (w : Fin s → B) := (blockCompletions (I w) start stop).card
  let fallback := stock (Classical.choice (inferInstance : Nonempty B))
  let want := maskedSelector P initial size start pos base fallback
  let want' (l : List B) := want (l.map stock)
  let obs (v : (Fin s → B) × (Fin k → B)) := PredictableTrials.observe want' (fun l a => l++[a]) [] s k v.1 v.2
  let records (v : (Fin s → B) × (Fin k → B)) := chronologicalGroups B N g (obs v)
  let gain (v : (Fin s → B) × (Fin k → B)) := realizedInterfaces g (C v.1)
    (numberedMatch (fun a => size (stock a).val) (fun a => (stock a).val ∈ reserved) (records v))
  have hC (w : Fin s → B) : C w/g-1 ≤ N := (Nat.sub_le ..).trans
    (Nat.div_le_div_right (P.masked_block_birth_count initial size start stop pos base hmask (stock ∘ w)))
  have h := ss_calendar_observe (fun a => size (stock a).val) (fun a => (stock a).val ∈ reserved)
    (fun a => ⟨(hA (stock a).val).1,(stock a).property⟩) hg C hC (chronologicalGroups B N g)
    want' (fun l a => l++[a]) []
  change _ ≤ q.average gain + 2*(g:ℝ) + 25*(N:ℝ)*Real.sqrt (g:ℝ) at h
  have hbound (v : (Fin s → B) × (Fin k → B)) : gain v ≤ (virtualBlockScore (I v.1) start stop reserved:ℝ) := by
    have hp := P.numbered_gain_le_virtual_score initial size hI hA start stop pos hm base fallback
      (stock ∘ v.1) (stock ∘ v.2) hmask hin reserved
    have hp' : PredictableTrials.observe want (fun l a => l++[a]) [] s k (stock ∘ v.1) (stock ∘ v.2) = stock ∘ obs v :=
      observe_map_small stock want [] s k v.1 v.2
    change realizedInterfaces g (C v.1) (numberedMatch (fun a : Small size => size a.val) (fun a => a.val ∈ reserved)
      (chronologicalGroups (Small size) N g (PredictableTrials.observe want (fun l a => l++[a]) [] s k (stock ∘ v.1) (stock ∘ v.2)))) ≤ _ at hp
    rw [hp'] at hp
    apply le_trans (le_of_eq ?_) hp
    apply Finset.sum_congr rfl
    intro j _
    unfold numberedMatch
    have hm (a : Fin (N+1)) : chronologicalGroups (Small size) N g (stock ∘ obs v) a =
        fun j => Prod.map stock stock (records v a j) := funext (chronologicalGroups_map stock N g (obs v) a)
    rw [hm j.castSucc,hm j.succ]
    have he : flattenGroup (Small size) g (fun j' => Prod.map stock stock (records v j.succ j')) = stock ∘ flattenGroup B g (records v j.succ) :=
      funext (flattenGroup_map stock g (records v j.succ))
    rw [he,ssMatch_map]
    rfl
  have hh := finite_avg_mono q hbound
  have hq := average_uniform_word_product s k (fun v : (Fin s → B) × (Fin k → B) =>
    (virtualBlockScore (I v.1) start stop reserved:ℝ))
  change q.average gain ≤ q.average (fun v => (virtualBlockScore (I v.1) start stop reserved:ℝ)) at hh
  rw [hq] at hh
  simp only [CycleLaw.average_const] at hh
  change _ ≤ p.average (fun w => (virtualBlockScore (I w) start stop reserved:ℝ)) + 2*(g:ℝ) + 25*(N:ℝ)*Real.sqrt (g:ℝ)
  exact h.trans (add_le_add_right (add_le_add_right hh _) _)

end
end BFAsymptotic.WarmClock
