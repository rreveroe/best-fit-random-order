import BFAsymptotic.NodeTransition

namespace BFAsymptotic.ExactNode
open TierKey Finset

structure Graph (rows letters : ℕ) where
  stock : Fin rows → NodeStock
  jump : Fin rows → Fin letters → Fin rows

def jumpOK {rows letters : ℕ} (g : Graph rows letters) (types : Fin letters → LayerLetter)
    (limit : ℕ) (j : Fin rows) : Bool :=
  stopNode limit (g.stock j) || (List.finRange letters).all
    (fun a => decide (g.stock (g.jump j a) = nextNode (g.stock j) (types a)))

theorem jump_sound {rows letters : ℕ} (g : Graph rows letters) (types : Fin letters → LayerLetter)
    (limit : ℕ) (j : Fin rows) (h : jumpOK g types limit j = true)
    (hn : ¬ stopNode limit (g.stock j) = true) (a : Fin letters) :
    g.stock (g.jump j a) = nextNode (g.stock j) (types a) := by
  unfold jumpOK at h
  rw [Bool.or_eq_true_iff] at h
  exact of_decide_eq_true (List.all_eq_true.mp (h.resolve_left hn) a (by simp))

/-- Pure rational backwards evaluator on the finite graph. An array is
built once for each time slice; initial emptiness uses a separate flag. -/
def values {rows letters : ℕ} (g : Graph rows letters) (types : Fin letters → LayerLetter)
    (limit : ℕ) (mass : Fin letters → ℚ) (c : ℚ) (boundary : NodeStock → ℚ) : ℕ → Array ℚ
  | 0 => Array.ofFn (fun j : Fin rows => boundary (g.stock j))
  | n+1 =>
    let tail := values g types limit mass c boundary n
    Array.ofFn fun j : Fin rows =>
      if stopNode limit (g.stock j) then boundary (g.stock j) else
        (List.ofFn fun a => mass a*(payNode c (g.stock j) (types a) + tail[(g.jump j a).val]?.getD 0)).sum

theorem size_values {rows letters : ℕ} (g : Graph rows letters) (types : Fin letters → LayerLetter)
    (limit : ℕ) (mass : Fin letters → ℚ) (c : ℚ) (boundary : NodeStock → ℚ) (n : ℕ) :
    (values g types limit mass c boundary n).size = rows := by
  cases n <;> simp [values]

theorem values_sound {rows letters : ℕ} (g : Graph rows letters) (types : Fin letters → LayerLetter)
    (limit : ℕ) (mass : Fin letters → ℚ) (c : ℚ) (boundary : NodeStock → ℚ)
    (hmass : ∑ a, mass a = 1) (hj : ∀ j, jumpOK g types limit j = true) (n : ℕ) (j : Fin rows) :
    (values g types limit mass c boundary n)[j.val]?.getD 0 =
      mean mass n (score (fun s a => nextNode s (types a)) (fun s => stopNode limit s = true)
        (fun s a => payNode c s (types a)) boundary n (g.stock j)) := by
  let v (n : ℕ) (j : Fin rows) := (values g types limit mass c boundary n)[j.val]?.getD 0
  have hv (n : ℕ) (j : Fin rows) : j.val < (values g types limit mass c boundary n).size :=
    (size_values g types limit mass c boundary n).symm ▸ j.isLt
  have ho (f : Fin rows → ℚ) (j : Fin rows) : (Array.ofFn f)[j.val]?.getD 0 = f j := by
    rw [getElem?_pos _ _ (by simp [j.isLt]), Array.getElem_ofFn]; rfl
  have hz (j : Fin rows) : v 0 j = boundary (g.stock j) := ho _ _
  have hs (n : ℕ) (j : Fin rows) : v (n+1) j =
      if stopNode limit (g.stock j) then boundary (g.stock j)
      else (List.ofFn fun a => mass a*(payNode c (g.stock j) (types a)+v n (g.jump j a))).sum := ho _ _
  exact recurrence_sound mass hmass (fun s a => nextNode s (types a)) (fun s => stopNode limit s = true)
    (fun s a => payNode c s (types a)) boundary g.stock g.jump v n (fun _ => True)
    (fun j _ hn a => ⟨trivial,jump_sound g types limit j (hj j) hn a⟩)
    (fun j _ => hz j)
    (fun h _ j _ ht => by cases h with | zero => exact hz j | succ h => rw [hs,if_pos ht])
    (fun h _ j _ hn => by rw [hs,if_neg hn,List.sum_ofFn]) n le_rfl j trivial

/-- An enumeration by a proved equivalence, not by assuming a numeric
encoding enumerates every physical letter. -/
def codedAlphabet (k : ℕ) : Fin (4+2*k) ≃ NodeLetter k :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv.symm.trans
    (Equiv.prodCongr finTwoEquiv (Equiv.refl _))))

theorem indexed_node_average {k d : ℕ} (e : Fin d ≃ NodeLetter k)
    (n limit : ℕ) (p : LayerScale) (settle : Multiset CoarseAtom → ℚ) (c : ℚ) :
    nodeAverage n limit k p settle c =
      mean (nodeMass k ∘ e) n
        (score (fun s a => nextNode s (letterOfNode (e a))) (fun s => stopNode limit s = true)
          (fun s a => payNode c s (letterOfNode (e a))) (finish settle ∘ remember) n ([],false)) := by
  classical
  unfold nodeAverage mean
  let E : (Fin n → Fin d) ≃ (Fin n → NodeLetter k) := Equiv.piCongrRight (fun _ => e)
  rw [← E.sum_comp (fun w => (∏ i, nodeMass k (w i)) * cutoffScore limit p settle c (List.ofFn (letterOfNode ∘ w)))]
  apply sum_congr rfl
  intro w _
  have hu : letterOfNode ∘ E w = (letterOfNode ∘ e) ∘ w := rfl
  rw [hu,← exact_word_eq p limit settle c]
  unfold exactWord
  rw [score_forget,score_pullback]
  rfl

/-- Compact representation of proposed finite stocks; all transitions
are checked after decoding. A malformed decoder input cannot bypass the
graph coverage check. -/
def decodeTierKey (v : ℕ) : TierKey :=
  if v < 128 then .triple ((v:ℤ)-64)
  else if v < 384 then .mixed (Fin.ofNat 256 (v-128))
  else if v < 400 then .innerPair (Fin.ofNat 4 ((v-384)/4)) (Fin.ofNat 4 ((v-384)%4))
  else if v < 656 then .outerPair (Fin.ofNat 256 (v-400))
  else if v < 660 then .single (.small (.inner (Fin.ofNat 4 (v-656))))
  else if v < 916 then .single (.small (.outer (Fin.ofNat 256 (v-660))))
  else .single (.large (Fin.ofNat 256 (v-916)))

def unpackTierStock : ℕ → ℕ → List TierKey
  | 0, _ => []
  | n+1, v => if v = 0 then [] else decodeTierKey (v%2048-1) :: unpackTierStock n (v/2048)

def packedGraph (rows letters : ℕ) (data : ℕ → ℕ × Array ℕ) : Graph (rows+1) letters where
  stock j := (unpackTierStock 24 (data j.val).1, decide (j.val ≠ 0))
  jump j a := Fin.ofNat (rows+1) (((data j.val).2[a.val]?).getD 0)

end BFAsymptotic.ExactNode
