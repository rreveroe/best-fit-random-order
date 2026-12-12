import BFAsymptotic.WarmCalendarWindow

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag
open scoped Classical

noncomputable section
variable {A : Type*}

def allPairBirths (I : Input A) : Finset (Clock I) := Finset.univ.filter (PairBirth I)

private def pairTally (s : Table) : ℕ := tally (fun b => (warmBinTotals b.log).pairs) s

private theorem pairTally_book (s : Table) : pairTally s = (warmTotals (book s)).pairs := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (warmBinTotals b.log).pairs+pairTally s = (warmBinTotals b.log).pairs+(warmTotals (book s)).pairs
    rw [ih]

private theorem pairs_put (b : Box) (r : WarmTag) (x : ℝ) :
    (warmBinTotals (put b r x).log).pairs = (warmBinTotals b.log).pairs+(if r = S ∧ SingleSeed b then 1 else 0) := by
  rcases b with ⟨y,⟨old,tags⟩⟩
  cases old
  · cases tags with
    | nil => cases r <;> simp [SingleSeed,put,warmBinTotals]
    | cons p ps =>
      cases ps with
      | nil => cases p <;> cases r <;> simp [SingleSeed,put,warmBinTotals]
      | cons q qs => cases p <;> cases q <;> cases r <;> simp [SingleSeed,put,warmBinTotals]
  · simp [SingleSeed,put,warmBinTotals]

private theorem pairs_open (s : Table) (r : WarmTag) (x : ℝ) : pairTally (openBin s r x) = pairTally s := by
  unfold pairTally
  rw [tally_open]
  cases r <;> simp [warmBinTotals]

private theorem pairs_fill (s : Table) (j : Fin s.length) (r : WarmTag) (x : ℝ) :
    pairTally (fill s j r x) = pairTally s+(if r = S ∧ SingleSeed (s.get j) then 1 else 0) :=
  tally_fill _ _ _ _ _ _ (pairs_put _ _ _)

private theorem pairs_step (I : Input A) (t : Clock I) :
    pairTally (I.frame (t.val+1)) = pairTally (I.frame t.val)+(if PairBirth I t then 1 else 0) := by
  let s := I.frame t.val
  cases he : I.action t.val with
  | regular a =>
    cases ht : target (loads s) (I.size a) with
    | none =>
      have hn : ¬ PairBirth I t := by
        rintro ⟨c,j,b,hc,hj,hb,_⟩
        have h : land I.size s (.regular a) = some j := by simpa only [Input.dest,he] using hj
        have hj' : s.length = j := by simpa [land,ht] using h
        have hlt := (List.getElem?_eq_some_iff.mp hb).choose
        change j < s.length at hlt
        omega
      change pairTally (replay I.size s (I.action t.val)) = _
      rw [he,replay,ht,pairs_open,if_neg hn,Nat.add_zero]
    | some j =>
      let i : Fin s.length := ⟨j.val,by simpa [loads] using j.isLt⟩
      have hDest : I.dest t.val = some i.val := by simp [Input.dest,he,land,s,ht,i]
      have hpair : PairBirth I t ↔ role (I.size a) = S ∧ SingleSeed (s.get i) := by
        have hrole : role (I.size a) = S ↔ I.size a ≤ 1/2 := by
          unfold role
          split
          · rename_i h
            simp only [reduceCtorEq,not_le_of_gt h]
          · rename_i h
            have heq := not_lt.mp h
            simp only [heq]
        constructor
        · rintro ⟨c,k,b,hc,hk,hb,hs⟩
          have ha : c = a := Action.regular.inj (hc.1.symm.trans he)
          subst c
          have hk' : k = i.val := Option.some.inj (hk.symm.trans hDest)
          subst k
          have hh : s.get i = b := by
            have heq : s[i.val]? = some (s.get i) := List.getElem?_eq_getElem i.isLt
            exact Option.some.inj (heq.symm.trans hb)
          exact ⟨hrole.mpr hc.2,hh ▸ hs⟩
        · rintro ⟨ha,hb⟩
          exact ⟨a,i.val,s.get i,⟨he,hrole.mp ha⟩,hDest,List.getElem?_eq_getElem i.isLt,hb⟩
      change pairTally (replay I.size s (I.action t.val)) = _
      rw [he,replay,ht,pairs_fill,propext hpair]
      by_cases hp : role (I.size a) = S ∧ SingleSeed (s.get i)
      · rw [if_pos hp,if_pos hp]
      · rw [if_neg hp,if_neg hp]
  | extraOpen x =>
    have hn : ¬ PairBirth I t := by rintro ⟨a,_,_,ha,_⟩; simp [SmallAt,he] at ha
    change pairTally (replay I.size s (I.action t.val)) = _
    rw [he,replay,pairs_open,if_neg hn,Nat.add_zero]
  | extraFill j x =>
    have hn : ¬ PairBirth I t := by rintro ⟨a,_,_,ha,_⟩; simp [SmallAt,he] at ha
    change pairTally (replay I.size s (I.action t.val)) = _
    rw [he,replay,if_neg hn,Nat.add_zero]
    split
    · rw [pairs_fill]
      simp only [reduceCtorEq,false_and,if_false,Nat.add_zero]
      rfl
    · rfl
  | skip =>
    have hn : ¬ PairBirth I t := by rintro ⟨a,_,_,ha,_⟩; simp [SmallAt,he] at ha
    change pairTally (replay I.size s (I.action t.val)) = _
    rw [he,replay,if_neg hn,Nat.add_zero]

/-- The final SSS/SS-first-two tally counts exactly the original-clock
SS completions, irrespective of later fills. -/
theorem clock_pairs_eq_ledger (I : Input A) : (allPairBirths I).card = (warmTotals (book (I.frame I.n))).pairs := by
  let localBirths (q : ℕ) := Finset.univ.filter (fun t : Clock I => t.val < q ∧ PairBirth I t)
  have hstep (q : ℕ) (hq : q < I.n) : (localBirths (q+1)).card = (localBirths q).card+(if PairBirth I ⟨q,hq⟩ then 1 else 0) := by
    let j : Clock I := ⟨q,hq⟩
    have hf : localBirths (q+1) = if PairBirth I j then insert j (localBirths q) else localBirths q := by
      by_cases hp : PairBirth I j
      · rw [if_pos hp]
        ext i
        simp only [localBirths,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        constructor
        · rintro ⟨hi,hp'⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
          · exact Or.inr ⟨h,hp'⟩
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | ⟨hi,hp'⟩)
          · exact ⟨Nat.lt_succ_self _,hp⟩
          · exact ⟨hi.step,hp'⟩
      · rw [if_neg hp]
        ext i
        simp only [localBirths,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hi,hp'⟩
          refine ⟨?_,hp'⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
          · exact h
          · exact False.elim (hp ((Fin.ext h : i = j) ▸ hp'))
        · rintro ⟨hi,hp'⟩; exact ⟨hi.step,hp'⟩
    change (localBirths (q+1)).card = (localBirths q).card+(if PairBirth I j then 1 else 0)
    rw [hf]
    by_cases hp : PairBirth I j
    · simp [hp,Finset.card_insert_of_notMem (show j ∉ localBirths q by simp [localBirths,j])]
    · simp only [hp,if_false,Nat.add_zero]
  have ha (q : ℕ) (hq : q ≤ I.n) : (localBirths q).card = pairTally (I.frame q) := by
    induction q with
    | zero =>
      have hb (s : State) : pairTally (beginWith s) = 0 := by
        induction s with
        | nil => rfl
        | cons x s ih => change 0+pairTally (beginWith s) = 0; rw [ih]
      simp [localBirths,Input.frame,hb]
    | succ q ih =>
      have hq' : q < I.n := Nat.lt_of_succ_le hq
      rw [hstep q hq',ih hq'.le]
      exact (pairs_step I ⟨q,hq'⟩).symm
  have hfinal : localBirths I.n = allPairBirths I := by ext a; simp [localBirths,allPairBirths]
  rw [← hfinal,ha I.n le_rfl,pairTally_book]

end
end BFAsymptotic.WarmClock
