import BFAsymptotic.NodeFastCheck

namespace BFAsymptotic.ExactNode
open TierKey

/-- Legal keys in the numeral encoding respect every strict greedy
priority. Within an equal-priority class the code may distinguish keys;
that does not reverse any strict comparison. -/
theorem priority_code_lt {a b : TierKey} (ha : keyEncodable a) (hb : keyEncodable b)
    (h : precedes a b) : keyCode a < keyCode b := by
  let floorCode : ℕ → ℕ := fun q => if q=0 then 0 else if q=1 then 128 else if q=2 then 384 else if q=3 then 656 else 2048
  have floor_mono : Monotone floorCode := by
    intro i j hij
    dsimp [floorCode]
    split <;> split <;> repeat' first | split | omega
  have bounds (a : TierKey) : floorCode a.phase ≤ keyCode a ∧ keyCode a < floorCode (a.phase+1) := by
    cases a with
    | triple z =>
      change 0 ≤ (z+64).toNat % 128 ∧ (z+64).toNat % 128 < 128
      exact ⟨Nat.zero_le _, Nat.mod_lt _ (by decide)⟩
    | mixed i => have hi := i.isLt; change 128 ≤ 128+i.val ∧ 128+i.val < 384; omega
    | innerPair i j =>
      have hi := i.isLt
      have hj := j.isLt
      change 384 ≤ 384+4*i.val+j.val ∧ 384+4*i.val+j.val < 656
      omega
    | outerPair i => have hi := i.isLt; change 384 ≤ 400+i.val ∧ 400+i.val < 656; omega
    | single x =>
      cases x with
      | large i => have hi := i.isLt; change 656 ≤ 916+i.val ∧ 916+i.val < 2048; omega
      | small x =>
        cases x with
        | inner i => have hi := i.isLt; change 656 ≤ 656+i.val ∧ 656+i.val < 2048; omega
        | outer i => have hi := i.isLt; change 656 ≤ 660+i.val ∧ 660+i.val < 2048; omega
  rcases h with h | h
  · exact (bounds a).2.trans_le ((floor_mono (Nat.succ_le_of_lt h)).trans (bounds b).1)
  · have tripleCode (z : ℤ) (hz : -64 ≤ z ∧ z < 64) : keyCode (.triple z) = (z+64).toNat := by
      change (z+64).toNat % 128 = (z+64).toNat
      exact Nat.mod_eq_of_lt (by omega)
    cases a <;> cases b <;> try solve | cases h
    · rename_i u v
      have hlt : u<v := h
      have hua : -64 ≤ u ∧ u < 64 := ha
      have hve : -64 ≤ v ∧ v < 64 := hb
      rw [tripleCode u hua,tripleCode v hve]
      omega
    · rename_i i j
      have he : i.val < j.val := h
      change 128+i.val < 128+j.val
      omega

/-- The flag verifies a nondecreasing key-code order once per row. -/
def codesSorted : List TierKey → Bool
  | [] | [_] => true
  | a::b::rest => decide (keyCode a ≤ keyCode b) && codesSorted (b::rest)

theorem codes_sorted_sound (u : List TierKey) (h : codesSorted u = true) :
    u.Pairwise (fun a b => keyCode a ≤ keyCode b) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b u =>
      have he := Bool.and_eq_true_iff.mp h
      have hab : keyCode a ≤ keyCode b := of_decide_eq_true he.1
      have hh := ih he.2
      refine List.pairwise_cons.mpr ⟨?_, hh⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp hh).1 c hc)

def firstFit (a : LayerLetter) : List TierKey → Option TierKey
  | [] => none
  | b::u => if fits a b then some b else firstFit a u

private theorem pick_mem {a : LayerLetter} {u : List TierKey} {b : TierKey} (h : pick a u = some b) : b ∈ u := by
  induction u with
  | nil => cases h
  | cons a₀ u ih =>
    rw [pick] at h
    split at h
    · split at h
      · have he := Option.some.inj h
        subst b; exact List.mem_cons_self ..
      · rename_i c hc
        split at h
        · have he := Option.some.inj h
          subst b; exact List.mem_cons_of_mem _ (ih hc)
        · have he := Option.some.inj h
          subst b; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- On checked sorted code rows, stop at the first feasible key rather
than folding the entire exact greedy picker for each arrival. -/
theorem first_fit_eq_pick (a : LayerLetter) (u : List TierKey)
    (hs : u.Pairwise (fun b c => keyCode b ≤ keyCode c)) (hv : ∀ b ∈ u, keyEncodable b) :
    firstFit a u = pick a u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    by_cases h : fits a b
    · rw [firstFit, pick, if_pos h, if_pos h]
      cases htail : pick a u with
      | none => rfl
      | some c =>
        have hc := pick_mem htail
        have hbc := (List.pairwise_cons.mp hs).1 c hc
        have hvb := hv b (List.mem_cons_self ..)
        have hvc := hv c (List.mem_cons_of_mem _ hc)
        have hn : ¬precedes c b := fun he => not_lt_of_ge hbc (priority_code_lt hvc hvb he)
        simp only [if_neg hn]
    · rw [firstFit,pick,if_neg h,if_neg h]
      exact ih (List.pairwise_cons.mp hs).2 (fun c hc => hv c (List.mem_cons_of_mem _ hc))

def evalSorted (a : LayerLetter) (u : List TierKey) : List TierKey × ℕ :=
  match firstFit a u with
  | none => (.single a::u,1)
  | some b => (u.erase b ++ (after b a).toList,0)

theorem eval_sorted_eq (a : LayerLetter) (u : List TierKey) (hs : codesSorted u = true)
    (hv : ∀ b ∈ u, keyEncodable b) : evalSorted a u = eval a u := by
  unfold evalSorted eval
  rw [first_fit_eq_pick a u (codes_sorted_sound u hs) hv]
  rfl

end BFAsymptotic.ExactNode
