import BFAsymptotic.ThresholdBlockTrace

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

theorem received_nonneg (s : State) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) (j k : ℕ) : 0 ≤ received s xs j k := by
  unfold received
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hx _ (List.get_mem _ _)
  · exact le_rfl

theorem received_mono (s : State) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) (j : ℕ) : Monotone (received s xs j) := by
  intro a b hab
  unfold received
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i.val < a ∧ blockDest s xs i = j
  · rw [if_pos h,if_pos ⟨h.1.trans_le hab,h.2⟩]
  · rw [if_neg h]
    split
    · exact hx _ (List.get_mem _ _)
    · exact le_rfl

def fillerVolume (t : ℝ) (xs : List ℝ) : ℝ := ∑ i : Fin xs.length, if xs.get i ≤ t then xs.get i else 0

theorem received_sum_le_where (s : State) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x)
    (T : Finset ℕ) (P : Fin xs.length → Prop)
    (hall : ∀ i, blockDest s xs i ∈ T → P i) :
    ∑ j ∈ T, received s xs j xs.length ≤ ∑ i : Fin xs.length, if P i then xs.get i else 0 := by
  unfold received
  simp only [Fin.isLt,true_and]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have he : (∑ j ∈ T, if blockDest s xs i = j then xs.get i else 0) = if blockDest s xs i ∈ T then xs.get i else 0 := by
    simp_rw [eq_comm (a := blockDest s xs i)]
    simp only [Finset.sum_ite_eq']
  rw [he]
  by_cases h : blockDest s xs i ∈ T
  · simp only [if_pos h,if_pos (hall i h),le_refl]
  · rw [if_neg h]
    split
    · exact hx _ (List.get_mem _ _)
    · exact le_rfl

private theorem step_len_le_succ (s : State) (x : ℝ) : (step s x).length ≤ s.length+1 := by
  cases ht : target s x <;> simp [step,ht]

/-- Each new box has one ordinary opening at its original index. -/
theorem new_index_opened (s : State) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x)
    (j : Fin (runFrom s xs).length) (hj : s.length ≤ j.val) : NormallyOpened (runFrom s xs) j := by
  have hp : ∃ k, k ≤ xs.length ∧ j.val < (blockFrame s xs k).length :=
    ⟨xs.length,le_rfl,by rw [blockFrame_final]; exact j.isLt⟩
  let k := Nat.find hp
  obtain ⟨hk,hj'⟩ := Nat.find_spec hp
  have hk0 : k ≠ 0 := by
    intro he
    have h : j.val < (blockFrame s xs 0).length := he ▸ hj'
    simp [blockFrame,runFrom] at h
    omega
  obtain ⟨l,hl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  let q : Fin xs.length := ⟨l,by omega⟩
  let before := blockFrame s xs l
  have hle : before.length ≤ j.val := by
    by_contra! h
    exact (Nat.find_min hp (show l < k by omega)) ⟨by omega,h⟩
  have hb : j.val < (step before (xs.get q)).length := by
    rw [← blockFrame_succ s xs q]
    exact hl ▸ hj'
  have hidx : j.val = before.length := by
    have h := step_len_le_succ before (xs.get q)
    omega
  have hopen : target before (xs.get q) = none := by
    cases he : target before (xs.get q) with
    | none => rfl
    | some i => simp only [step,he,List.length_set,hidx,lt_self_iff_false] at hb
  have hr := frame_reach s xs hx (show q.val+1 ≤ xs.length by omega)
  rw [blockFrame_succ,blockFrame_final] at hr
  exact ⟨before,xs.get q,hidx,hopen,hr⟩

/-- A normal BF block opens at most one plus twice its own incoming
volume. The charge is for new addresses only. -/
theorem block_new_volume (s : State) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) :
    (((runFrom s xs).length-s.length:ℕ):ℝ) ≤ 1+2*xs.sum := by
  let z := runFrom s xs
  let G := (Finset.range z.length).filter (fun j => s.length ≤ j)
  let B := G.filter (fun j => loadAt z j ≤ 1/2)
  have hb : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hI := (Finset.mem_filter.mp hi)
    have hJ := (Finset.mem_filter.mp hj)
    obtain ⟨hi',his⟩ := Finset.mem_filter.mp hI.1
    obtain ⟨hj',hjs⟩ := Finset.mem_filter.mp hJ.1
    let p : Fin z.length := ⟨i,Finset.mem_range.mp hi'⟩
    let q : Fin z.length := ⟨j,Finset.mem_range.mp hj'⟩
    have hp : z.get p ≤ 1/2 := by
      change z[i]'p.isLt ≤ 1/2
      have hlt : i < z.length := p.isLt
      simpa only [loadAt,List.getElem?_eq_getElem hlt,Option.getD_some] using hI.2
    have hq : z.get q ≤ 1/2 := by
      change z[j]'q.isLt ≤ 1/2
      have hlt : j < z.length := q.isLt
      simpa only [loadAt,List.getElem?_eq_getElem hlt,Option.getD_some] using hJ.2
    have he := warm_terminal_regular_small_unique z p q (new_index_opened s xs hx p his)
      (new_index_opened s xs hx q hjs) hp hq
    exact congrArg Fin.val he
  let C := G.filter (fun j => ¬loadAt z j ≤ 1/2)
  have hC : B.card+C.card = G.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have hv : (C.card:ℝ) ≤ 2*xs.sum := by
    have h : (C.card:ℝ) ≤ ∑ j ∈ C, 2*loadAt z j := by
      rw [Finset.card_eq_sum_ones,Nat.cast_sum]
      apply Finset.sum_le_sum
      intro j hj
      have ho : (1:ℝ)/2 < loadAt z j := lt_of_not_ge (Finset.mem_filter.mp hj).2
      simp only [Nat.cast_one]
      linarith only [ho]
    rw [← Finset.mul_sum] at h
    have he (j : ℕ) (hj : j ∈ C) : loadAt z j = received s xs j xs.length := by
      have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      dsimp only [z]
      rw [← blockFrame_final,block_load_received s xs j xs.length le_rfl]
      simp [loadAt,List.getElem?_eq_none hs]
    have hs : (∑ j ∈ C, loadAt z j) ≤ xs.sum := by
      rw [Finset.sum_congr rfl he]
      have h' := received_sum_le_where s xs hx C (fun _ => True) (fun _ _ => trivial)
      simpa [← List.sum_ofFn, List.ofFn_getElem] using h'
    linarith only [h,hs]
  have hg : G.card = z.length-s.length := by
    have he : G = Finset.range z.length \ Finset.range s.length := by
      ext j; simp [G,not_lt]
    have hl := (warm_reach_extends (reach_run s xs hx)).1
    rw [he,Finset.card_sdiff_of_subset (Finset.range_mono hl),Finset.card_range,Finset.card_range]
  rw [← hg,← hC,Nat.cast_add]
  have hb' : (B.card:ℝ) ≤ 1 := by exact_mod_cast hb
  linarith only [hb',hv]

end
end BFAsymptotic
