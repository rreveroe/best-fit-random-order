import BFAsymptotic.BellmanCertificate

namespace BFAsymptotic.Bellman
open CycleLaw

theorem rowBounds (D : Data) (V : Valid D) {i : ℕ} (hi : i < D.length) :
    1 ≤ (D.row i).upper ∧ ((D.row i).stock = [] ↔ i = 0) ∧
    (mAtom ∉ (D.row i).stock → (D.row i).upper ≤ highUpper ∧ highLower ≤ (D.row i).lower) ∧
    (if i = 0 then (D.row i).upper = 1 ∧ (D.row i).lower = 0 ∧ upperAt D i ≤ startBound
      else upperAt D i ≤ (D.row i).upper ∧ (D.row i).lower ≤ lowerAt D i) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (V.rows i hi)).1

private theorem checkedMove (D : Data) (V : Valid D) {i : ℕ} (hi : i < D.length) (j : Fin 6)
    (u : List CoarseAtom) (o : ℕ) (hm : (u,o) ∈ envelopeEval (letter j) (D.row i).stock) :
    moveOK D (D.col i j) (decide (sat (D.row i))) (u,o) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (V.rows i hi)).2 _ (by simp)) _ hm

theorem normalDestination (D : Data) (V : Valid D) {i : ℕ} (hi : i < D.length) (j : Fin 6)
    (u : List CoarseAtom) (o : ℕ) (hm : (u,o) ∈ envelopeEval (letter j) (D.row i).stock) :
    ∃ q : ℕ × ℕ, q.1 < D.length ∧ (q.2 = 0 ∨ sat (D.row q.1)) ∧
      (u : EnvelopeStock) = addMixed q.2 ((D.row q.1).stock : EnvelopeStock) ∧
      destUpper D q ≤ (D.col i j).upper ∧ (D.col i j).lower ≤ destLower D q+(o : ℚ) := by
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (checkedMove D V hi j u o hm)).1
  have hb' : q.1 < D.length ∧ (0 = 0 ∧ q.2 = 0 ∨ sat (D.row q.1)) ∧
      List.Perm (withExtra 0 u) (withExtra q.2 (D.row q.1).stock) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hq).1
  obtain ⟨hb,hc,hp⟩ := hb'
  have hv : destUpper D q ≤ (D.col i j).upper ∧ (D.col i j).lower ≤ destLower D q+(o : ℚ) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hq).2
  refine ⟨q,hb, hc.imp And.right id, ?_,hv⟩
  rw [← withExtra_bag]
  exact Quot.sound hp

theorem hiddenDestination (D : Data) (V : Valid D) {i : ℕ} (hi : i < D.length) (j : Fin 6)
    (hs : sat (D.row i)) (u : List CoarseAtom) (o : ℕ)
    (hm : (u,o) ∈ envelopeEval (letter j) (D.row i).stock) :
    ∃ q : ℕ × ℕ, q.1 < D.length ∧ sat (D.row q.1) ∧
      addMixed 1 (u : EnvelopeStock) = addMixed q.2 ((D.row q.1).stock : EnvelopeStock) := by
  have hp := (Bool.and_eq_true_iff.mp (checkedMove D V hi j u o hm)).2
  rw [decide_eq_true hs] at hp
  simp only [Bool.not_true, Bool.false_or] at hp
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hp
  have hb' : q.1 < D.length ∧ (1 = 0 ∧ q.2 = 0 ∨ sat (D.row q.1)) ∧
      List.Perm (withExtra 1 u) (withExtra q.2 (D.row q.1).stock) := of_decide_eq_true hq
  obtain ⟨hb,hc,hperm⟩ := hb'
  refine ⟨q,hb, ?_, ?_⟩
  · simpa using hc
  · rw [← withExtra_bag, ← withExtra_bag]
    exact Quot.sound hperm

/-- A proof-relevant finite representative and an unrestricted number of extra M's. -/
structure State (D : Data) where
  physical : ReplicaLift
  index : ℕ
  excess : ℕ
  bounded : index < D.length
  over : excess = 0 ∨ sat (D.row index)
  bag : (physical.view : EnvelopeStock) = addMixed excess ((D.row index).stock : EnvelopeStock)

namespace State

def start (D : Data) (V : Valid D) : State D where
  physical := ReplicaLift.empty
  index := 0
  excess := 0
  bounded := V.nonempty
  over := Or.inl rfl
  bag := by rw [(rowBounds D V V.nonempty).2.1.mpr rfl]; rfl

theorem empty_iff {D : Data} (V : Valid D) (s : State D) : s.physical.view = [] ↔ s.index = 0 := by
  have hx : s.excess = 0 ∨ mAtom ∈ (D.row s.index).stock := s.over.imp id sat_mem
  have hstock := (rowBounds D V s.bounded).2.1
  rw [← hstock]
  constructor
  · intro he
    have h := s.bag; rw [he] at h
    cases hd : s.excess with
    | zero =>
      rw [hd] at h
      exact (List.perm_nil.mp (Multiset.coe_eq_coe.mp h.symm))
    | succ k =>
      rw [hd] at h
      have hu := congrArg Multiset.card h
      simp [addMixed] at hu
  · intro he
    have h := s.bag
    rw [he] at h
    have hz : s.excess = 0 := hx.resolve_right (by simp [he])
    rw [hz] at h
    exact List.perm_nil.mp (Multiset.coe_eq_coe.mp h)

def indexLetter : ReplicaType → Fin 6
  | .inl (i,false) => if i.val = 0 then 1 else 0
  | .inl (i,true) => if i.val = 0 then 2 else 3
  | .inr (_,false) => 4
  | .inr (_,true) => 5

theorem indexLetter_spec (a : ReplicaType) : letter (indexLetter a) = letterClass (replicaLetter a) := by
  cases a with
  | inl w => obtain ⟨i,b⟩ := w; cases b <;> by_cases h : i.val = 0 <;> simp [indexLetter,letter,h,letterClass,replicaLetter]
  | inr w => obtain ⟨i,b⟩ := w; cases b <;> rfl

noncomputable def reward (s : ReplicaLift) (a : ReplicaType) : ℕ := (s.next a).full.length-s.full.length
noncomputable section

theorem next_exists {D : Data} (V : Valid D) (s : State D) (a : ReplicaType) :
    ∃ q : ℕ × ℕ, q.1 < D.length ∧ (q.2 = 0 ∨ sat (D.row q.1)) ∧
      ((s.physical.next a).view : EnvelopeStock) = addMixed q.2 ((D.row q.1).stock : EnvelopeStock) ∧
      (s.excess = 0 → destUpper D q ≤ (D.col s.index (indexLetter a)).upper ∧
        (D.col s.index (indexLetter a)).lower ≤ destLower D q+(reward s.physical a : ℚ)) := by
  let j := indexLetter a
  let r := D.row s.index
  have hp := coarse_step_stock (s.physical.next_coarse_and_reward a)
  rw [← indexLetter_spec a, s.bag] at hp
  change StockStep (letter j) (addMixed s.excess (r.stock : EnvelopeStock))
    ((s.physical.next a).view : EnvelopeStock) (reward s.physical a) at hp
  cases hx : s.excess with
  | zero =>
    rw [hx] at hp
    obtain ⟨u,hu,hbag⟩ := stock_step_eval_complete (letter j) hp r.stock rfl
    obtain ⟨q,hq,hs,he,hbound⟩ := normalDestination D V s.bounded j u _ hu
    exact ⟨q,hq,hs,hbag.symm.trans he,fun _ => hbound⟩
  | succ k =>
    have hs := s.over.resolve_left (by simp [hx])
    rw [hx] at hp
    obtain ⟨t,ht,htbag⟩ := stock_step_peel_all_mixed (k+1) (r.stock : EnvelopeStock) _ _ (sat_mem hs) hp
    obtain ⟨u,hu,hbag⟩ := stock_step_eval_complete (letter j) ht r.stock rfl
    obtain ⟨q,hq,hcap,he⟩ := hiddenDestination D V s.bounded j hs u _ hu
    refine ⟨(q.1,k+q.2),hq,Or.inr hcap,?_,by simp⟩
    rw [htbag, ← hbag, ← addMixed_add k 1, he, addMixed_add]

def next {D : Data} (V : Valid D) (s : State D) (a : ReplicaType) : State D :=
  let q := Classical.choose (next_exists V s a)
  let h := Classical.choose_spec (next_exists V s a)
  ⟨s.physical.next a,q.1,q.2,h.1,h.2.1,h.2.2.1⟩

theorem next_normal {D : Data} (V : Valid D) (s : State D) (a : ReplicaType) (hs : s.excess = 0) :
    let t := s.next V a
    destUpper D (t.index,t.excess) ≤ (D.col s.index (indexLetter a)).upper ∧
      (D.col s.index (indexLetter a)).lower ≤ destLower D (t.index,t.excess)+(reward s.physical a : ℚ) :=
  (Classical.choose_spec (next_exists V s a)).2.2.2 hs

end
end State
end BFAsymptotic.Bellman
