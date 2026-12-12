import BFAsymptotic.ThresholdInventoryLocal
import BFAsymptotic.WarmTrace

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Frame and destination on the real BF clock of a finite word. -/
def blockFrame (s : State) (xs : List ℝ) (k : ℕ) : State := runFrom s (xs.take k)

def blockDest (s : State) (xs : List ℝ) (k : Fin xs.length) : ℕ :=
  let a := blockFrame s xs k.val
  ((target a (xs.get k)).map Fin.val).getD a.length

theorem blockFrame_succ (s : State) (xs : List ℝ) (k : Fin xs.length) :
    blockFrame s xs (k.val+1) = step (blockFrame s xs k.val) (xs.get k) := by
  rw [blockFrame,List.take_succ_eq_append_getElem k.isLt,runFrom_append]
  rfl

theorem blockFrame_final (s : State) (xs : List ℝ) : blockFrame s xs xs.length = runFrom s xs := by
  simp [blockFrame]

theorem reach_run (s : State) (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) : WarmReach s (runFrom s xs) := by
  induction xs generalizing s with
  | nil => exact .refl
  | cons x xs ih =>
    exact (Relation.ReflTransGen.single (WarmMove.regular s x (h x (by simp)))).trans
      (ih (step s x) (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem frame_reach (s : State) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) {j k : ℕ} (h : j ≤ k) :
    WarmReach (blockFrame s xs j) (blockFrame s xs k) := by
  have he : (xs.take k).take j = xs.take j := by simp [List.take_take,Nat.min_eq_left h]
  have hsub : ∀ x ∈ (xs.take k).drop j, 0 ≤ x := fun x hx' => hx x
    ((List.take_sublist k xs).subset ((List.drop_sublist j (xs.take k)).subset hx'))
  have hr := reach_run (blockFrame s xs j) ((xs.take k).drop j) hsub
  unfold blockFrame at hr ⊢
  rw [← runFrom_append,← he,List.take_append_drop,he] at hr
  exact hr

/-- A box receives exactly the sum of the sizes assigned to its address.
The recurrence includes the instant at which a previously absent address
is appended. All other addresses are unchanged at that step. -/
def loadAt (s : State) (j : ℕ) : ℝ := s[j]?.getD 0

private theorem step_loadAt (s : State) (x : ℝ) (j : ℕ) :
    loadAt (step s x) j = loadAt s j +
      if ((target s x).map Fin.val).getD s.length = j then x else 0 := by
  cases ht : target s x with
  | none =>
    rw [step,ht]
    simp only [Option.map_none,Option.getD_none]
    rcases lt_trichotomy j s.length with h | rfl | h
    · have he : s.length ≠ j := ne_of_gt h
      simp [loadAt,List.getElem?_append_left h,he]
    · simp [loadAt]
    · have he : s.length ≠ j := ne_of_lt h
      have hn : j-s.length ≠ 0 := by omega
      simp [loadAt,List.getElem?_append_right h.le,List.getElem?_eq_none (Nat.le_of_lt h),he,hn]
  | some i =>
    rw [step,ht]
    simp only [Option.map_some,Option.getD_some]
    by_cases h : i.val = j
    · subst j
      simp [loadAt,List.get_eq_getElem]
    · simp [loadAt,List.getElem?_set_ne h,h]

theorem block_load_step (s : State) (xs : List ℝ) (k : Fin xs.length) (j : ℕ) :
    loadAt (blockFrame s xs (k.val+1)) j = loadAt (blockFrame s xs k.val) j+
      if blockDest s xs k = j then xs.get k else 0 := by
  rw [blockFrame_succ,step_loadAt]
  rfl

def received (s : State) (xs : List ℝ) (j k : ℕ) : ℝ :=
  ∑ i : Fin xs.length, if i.val < k ∧ blockDest s xs i = j then xs.get i else 0

private theorem received_succ (s : State) (xs : List ℝ) (k : Fin xs.length) (j : ℕ) :
    received s xs j (k.val+1) = received s xs j k.val + (if blockDest s xs k = j then xs.get k else 0) := by
  let f (i : Fin xs.length) := if blockDest s xs i = j then xs.get i else 0
  have hi (i : Fin xs.length) : (if i.val < k.val+1 ∧ blockDest s xs i = j then xs.get i else 0) =
      (if i.val < k.val ∧ blockDest s xs i = j then xs.get i else 0)+(if i=k then f i else 0) := by
    by_cases he : i = k
    · subst i; simp [f]
    · have he' : i.val ≠ k.val := fun h => he (Fin.ext h)
      have hh : i.val < k.val+1 ↔ i.val < k.val := by omega
      simp [hh,he]
  unfold received
  simp only [hi,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,f]

theorem block_load_received (s : State) (xs : List ℝ) (j k : ℕ) (hk : k ≤ xs.length) :
    loadAt (blockFrame s xs k) j = loadAt s j + received s xs j k := by
  induction k with
  | zero => simp [blockFrame,runFrom,received]
  | succ k ih =>
    let i : Fin xs.length := ⟨k,by omega⟩
    change loadAt (blockFrame s xs (i.val+1)) j = loadAt s j+received s xs j (i.val+1)
    rw [block_load_step,received_succ,ih (by omega),add_assoc]

theorem blockDest_open_or_old (s : State) (xs : List ℝ) (k : Fin xs.length) :
    let f := blockFrame s xs k.val
    (target f (xs.get k) = none ∧ blockDest s xs k = f.length) ∨
      ∃ j : Fin f.length, target f (xs.get k) = some j ∧ blockDest s xs k = j.val := by
  dsimp only
  cases h : target (blockFrame s xs k.val) (xs.get k) with
  | none => exact Or.inl ⟨rfl,by simp only [blockDest,h,Option.map_none,Option.getD_none]⟩
  | some j => exact Or.inr ⟨j,rfl,by simp only [blockDest,h,Option.map_some,Option.getD_some]⟩

end
end BFAsymptotic
