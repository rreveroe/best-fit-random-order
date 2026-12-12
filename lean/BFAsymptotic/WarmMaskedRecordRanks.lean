import BFAsymptotic.WarmEpochRanks

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling WarmTrials
open scoped Classical

noncomputable section
variable {A : Type*}

private theorem recorded_append {B : Type*} (want : List B → Bool) (h xs ys : List B) :
    recorded want (fun l a => l ++ [a]) h (xs++ys) =
      recorded want (fun l a => l ++ [a]) h xs ++ recorded want (fun l a => l ++ [a]) (h++xs) ys := by
  induction xs generalizing h with
  | nil => simp [recorded]
  | cons a xs ih =>
    simp only [List.cons_append,recorded,ih,List.append_assoc]
    split <;> rfl

private theorem nth_history {B : Type*} {s : ℕ} (w : Fin s → B) (i j : Fin s) (h : i < j) :
    ((List.ofFn w).take j.val)[i.val]? = some (w i) := by
  have hlt : i.val < ((List.ofFn w).take j.val).length := by simp [List.length_take,h]
  rw [List.getElem?_eq_getElem hlt]
  simp

private theorem rank_prefix_count {B : Type*} {s : ℕ} (w : Fin s → B) (want : List B → Bool)
    (n : ℕ) (hn : n ≤ s) :
    (recorded want (fun l a => l ++ [a]) [] ((List.ofFn w).take n)).length =
      ((Finset.univ : Finset (Fin s)).filter (fun i => i.val < n ∧ want ((List.ofFn w).take i.val) = true)).card := by
  induction n with
  | zero => simp [recorded]
  | succ n ih =>
    have hlt : n < s := Nat.lt_of_succ_le hn
    let j : Fin s := ⟨n,hlt⟩
    let Q := (Finset.univ : Finset (Fin s)).filter (fun i => i.val < n ∧ want ((List.ofFn w).take i.val) = true)
    let R := (Finset.univ : Finset (Fin s)).filter (fun i => i.val < n+1 ∧ want ((List.ofFn w).take i.val) = true)
    have h : n < (List.ofFn w).length := by simpa using hlt
    rw [List.take_succ_eq_append_getElem h,recorded_append,List.nil_append,List.length_append,ih (Nat.le_of_lt hlt)]
    change Q.card+(recorded want (fun l a => l ++ [a]) ((List.ofFn w).take n) [(List.ofFn w)[n]]).length = R.card
    have hcut (i : Fin s) : i.val < n+1 ↔ i.val < n ∨ i = j := by
      constructor
      · intro hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh | hh
        · exact Or.inl hh
        · exact Or.inr (Fin.ext hh)
      · rintro (hi | rfl)
        · exact hi.step
        · exact Nat.lt_succ_self _
    by_cases hj : want ((List.ofFn w).take n) = true
    · have he : R = insert j Q := by
        ext i
        simp only [R,Q,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,hcut]
        constructor
        · rintro ⟨hi,hp⟩; exact hi.elim (fun hi => Or.inr ⟨hi,hp⟩) Or.inl
        · rintro (rfl | ⟨hi,hp⟩)
          · exact ⟨Or.inr rfl,hj⟩
          · exact ⟨Or.inl hi,hp⟩
      simp [recorded,hj,he,Finset.card_insert_of_notMem (show j ∉ Q by simp [Q,j])]
    · have he : R = Q := by
        ext i
        simp only [R,Q,Finset.mem_filter,Finset.mem_univ,true_and,hcut]
        constructor
        · rintro ⟨(hi | rfl),hp⟩
          · exact ⟨hi,hp⟩
          · exact False.elim (hj hp)
        · rintro ⟨hi,hp⟩; exact ⟨Or.inl hi,hp⟩
      simp [recorded,hj,he]

/-- At every real selected clock in the exact fixed mask, the padded
observer has its actual label at the rank of that clock in the original
record. This is pathwise even if the epoch eventually remains incomplete. -/
theorem CausalPolicy.masked_record_at_rank {m u s k : ℕ} (P : CausalPolicy A m u) (initial : State)
    (size : A → ℝ) (start stop : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A)
    (fallback : Small size) (w : Fin s → Small size) (pad : Fin k → Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    (hin : ∀ j, start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < stop)
    (j : Fin s) (hW : wants (phaseBefore (P.run initial size (patch size pos base w)) start
      (P.calendar (.inl (pos j))).val) = true)
    (i : Fin k) (hRank : i.val = (recordedBefore (P.run initial size (patch size pos base w)) start
      (P.calendar (.inl (pos j))).val).card) :
    PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s k w pad i = w j := by
  let I := P.run initial size (patch size pos base w)
  let tick (j : Fin s) : Clock I := P.calendar (.inl (pos j))
  let want := maskedSelector P initial size start pos base fallback
  let xs := List.ofFn w
  let rs (ys : List (Small size)) := recorded want (fun l a => l++[a]) [] ys
  have hls (l : Fin s) : (xs.take l.val).length = l.val := by simp [xs]
  have hsel (l : Fin s) : want (xs.take l.val) = wants (phaseBefore I start (tick l).val) :=
    masked_selector_is_real P initial size start pos hm base fallback w l (xs.take l.val) (hls l) (fun a ha => nth_history w a l ha)
  have hmap (l : Fin s) : SmallAt I (tick l) (w l).val :=
    ⟨by simpa only [I,tick,patch_at] using P.run_on_regular initial size (patch size pos base w) (pos l), (w l).property⟩
  have hTick : StrictMono tick := P.chronological.comp hm
  let Q := (Finset.univ : Finset (Fin s)).filter (fun l => l.val < j.val ∧ want (xs.take l.val) = true)
  let T := recordedBefore I start (tick j).val
  have he : Q.map ⟨tick,hTick.injective⟩ = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨hlj,hlw⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hin l).1,hTick hlj,⟨(w l).val,hmap l⟩,(hsel l).symm ▸ hlw⟩
    · intro ht
      obtain ⟨hstart,hlt,⟨a,hsmall⟩,hf⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨v,hv,hval⟩ := P.regular_only initial size (patch size pos base w) t a hsmall.1
      have h₀ : ∃ l, pos l = v := by
        by_contra H
        have hs := hsmall.2
        change size a ≤ 1/2 at hs
        rw [← hval,patch,dif_neg H] at hs
        exact H (hmask v (by rw [hv]; exact hstart) (by rw [hv]; exact hlt.trans (hin j).2) hs)
      obtain ⟨l,rfl⟩ := h₀
      have hh : tick l = t := hv
      have hj' : l < j := hTick.lt_iff_lt.mp (hh.symm ▸ hlt)
      refine Finset.mem_map.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj',?_⟩,hh⟩
      rw [hsel l,hh]
      exact hf
  have hlen : (rs (xs.take j.val)).length = i.val := by
    have H := congrArg Finset.card he
    rw [Finset.card_map] at H
    dsimp only [rs,xs]
    rw [rank_prefix_count w want _ j.isLt.le]
    exact H.trans hRank.symm
  have hselj := (hsel j).trans hW
  have hx : j.val < xs.length := by simp [xs]
  have hw : xs[j.val] = w j := by simp [xs]
  have hex : rs xs = rs (xs.take j.val) ++ w j ::
      recorded want (fun l a => l++[a]) (xs.take j.val ++ [w j]) (xs.drop (j.val+1)) := by
    conv_lhs => rw [← List.take_append_drop (j.val+1) xs]
    rw [List.take_succ_eq_append_getElem hx,hw,List.append_assoc,List.singleton_append]
    simp only [rs,recorded_append,List.nil_append,recorded,if_pos hselj]
  have hb : i.val < (rs xs).length := by rw [hex,List.length_append,List.length_cons,hlen]; omega
  rw [observe_record_prefix want (fun l a => l++[a]) [] w pad i hb]
  have hd : (rs xs)[i.val] = w j := by
    simp only [hex,List.getElem_append_right (by omega : (rs (xs.take j.val)).length ≤ i.val),hlen,Nat.sub_self,List.getElem_cons_zero]
  exact hd

/-- The rank at a real trial has a real label, even in the presence of
independent padding after the end of the block. -/
theorem CausalPolicy.masked_record_at_clock {m u s k : ℕ} (P : CausalPolicy A m u) (initial : State)
    (size : A → ℝ) (start stop : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A)
    (fallback : Small size) (w : Fin s → Small size) (pad : Fin k → Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    (hin : ∀ j, start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < stop)
    (t : Clock (P.run initial size (patch size pos base w)))
    (ht : t ∈ trialClocks (P.run initial size (patch size pos base w)) start stop)
    (i : Fin k) (hRank : i.val = (recordedBefore (P.run initial size (patch size pos base w)) start t.val).card) :
    SmallAt (P.run initial size (patch size pos base w)) t
      ((PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s k w pad i).val) := by
  obtain ⟨hstart,hstop,⟨a,ha⟩,hwant⟩ := (mem_trialClocks _ _ _ _).mp ht
  obtain ⟨v,hv,hval⟩ := P.regular_only initial size (patch size pos base w) t a ha.1
  have h₀ : ∃ l, pos l = v := by
    by_contra H
    have hs := ha.2
    change size a ≤ 1/2 at hs
    rw [← hval,patch,dif_neg H] at hs
    exact H (hmask v (by rw [hv]; exact hstart) (by rw [hv]; exact hstop) hs)
  obtain ⟨l,rfl⟩ := h₀
  rw [patch_at] at hval
  have hobs := P.masked_record_at_rank initial size start stop pos hm base fallback w pad hmask hin l
    (by rw [hv]; exact hwant) i (by rw [hv]; exact hRank)
  rw [hobs,hval]
  exact ha

end
end BFAsymptotic.WarmClock
