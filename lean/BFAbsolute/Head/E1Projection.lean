import BFAbsolute.Head.MajorizationLMProtectE1
import BFAbsolute.Head.E1Count

namespace BFAbsolute.Head.E1Projection

open BFShared BFAbsolute.Cut

noncomputable section

variable {I : Instance} {π : Order I} {first : Fin I.n}

/-- An actual core with this code arrived strictly before the clock. -/
def Past (A : FullThirdMatching I) (π : Order I) (t x : ℕ) : Prop :=
  ∃ i : Fin I.n, i.val < t ∧ 1 / 3 < I.size (π i) ∧ A.code (π i) = x

/-- Each bit of the E1 state describes precisely the chronological prefix. -/
def MaskAt (A : FullThirdMatching I) (π : Order I) (t seen : ℕ) : Prop :=
  ∀ x, seen.testBit x = true ↔ Past A π t x

private theorem testBit_mark (seen x y : ℕ) :
    (seen ||| (1 <<< x)).testBit y = true ↔ seen.testBit y = true ∨ x = y := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    decide_eq_true_eq]

theorem past_succ (A : FullThirdMatching I) (j : Fin I.n) (x : ℕ) :
    Past A π (j.val + 1) x ↔
      Past A π j.val x ∨ (1 / 3 < I.size (π j) ∧ A.code (π j) = x) := by
  constructor
  · rintro ⟨i, hi, hc, he⟩
    by_cases h : i.val < j.val
    · exact Or.inl ⟨i, h, hc, he⟩
    · have eq : i = j := Fin.ext (by omega)
      exact Or.inr ⟨eq ▸ hc, eq ▸ he⟩
  · rintro (⟨i, hi, hc, he⟩ | ⟨hc, he⟩)
    · exact ⟨i, by omega, hc, he⟩
    · exact ⟨j, Nat.lt_succ_self _, hc, he⟩

theorem MaskAt.mark {A : FullThirdMatching I} {j : Fin I.n} {seen : ℕ}
    (h : MaskAt A π j.val seen) (hc : 1 / 3 < I.size (π j)) :
    MaskAt A π (j.val + 1) (seen ||| (1 <<< A.code (π j))) := by
  intro x
  rw [testBit_mark, h, past_succ]
  simp only [hc, true_and]

theorem MaskAt.dust {A : FullThirdMatching I} {j : Fin I.n} {seen : ℕ}
    (h : MaskAt A π j.val seen) (hc : ¬ 1 / 3 < I.size (π j)) :
    MaskAt A π (j.val + 1) seen := by
  intro x
  rw [h, past_succ]
  simp only [hc, false_and, or_false]

theorem MaskAt.nonzero {A : FullThirdMatching I} {t seen : ℕ}
    (h : MaskAt A π t seen) (hr : ThirdE1Residue I π first)
    (ht : thirdE1Start π first ≤ t) : seen ≠ 0 := by
  intro he
  have hlt : first.val < t := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans ht)
  have hb := (h (A.code (π first))).2 ⟨first, hlt, hr.firstCore, rfl⟩
  simp [he] at hb

/-- Earlier large ranks strictly below `j`, counted as distinct labels. -/
def earlierRanks (A : FullThirdMatching I) (π : Order I) (t j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range j).filter (fun r => Past A π t (6+r))

theorem MaskAt.earlier_eq {A : FullThirdMatching I} {t : ℕ} {s : E1Count.State}
    (h : MaskAt A π t s.seen) (j : ℕ) : E1Count.earlier s j = (earlierRanks A π t j).card := by
  classical
  unfold E1Count.earlier earlierRanks
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, Finset.mem_range, h (6+x)]

/-- Protection is triggered at the arrival's own clock, not recomputed from
later arrivals. The clock `t` only limits which protected larges may count. -/
def ProtectedBefore (A : FullThirdMatching I) (π : Order I) (t : ℕ) (l : Fin I.n) : Prop :=
  l.val < t ∧ 1 / 2 < I.size (π l) ∧ 3 ≤ (earlierRanks A π l.val (A.code (π l)-6)).card

/-- The option records exactly the maximum protected rank: it is absent iff
there is no protected arrival, and otherwise is attained and bounds them all. -/
def GuardAt (A : FullThirdMatching I) (π : Order I) (t : ℕ) (g : Option ℕ) : Prop :=
  g.elim (∀ l, ¬ ProtectedBefore A π t l)
    (fun b => (∃ l, ProtectedBefore A π t l ∧ A.code (π l)-6 = b) ∧
      ∀ l, ProtectedBefore A π t l → A.code (π l)-6 ≤ b)

private theorem protected_succ (A : FullThirdMatching I) (j l : Fin I.n) :
    ProtectedBefore A π (j.val + 1) l ↔ ProtectedBefore A π j.val l ∨
      (l = j ∧ 1 / 2 < I.size (π j) ∧ 3 ≤ (earlierRanks A π j.val (A.code (π j)-6)).card) := by
  unfold ProtectedBefore
  constructor
  · rintro ⟨ht, hl, hp⟩
    by_cases hlt : l.val < j.val
    · exact Or.inl ⟨hlt, hl, hp⟩
    · have eq : l = j := Fin.ext (by omega)
      exact Or.inr ⟨eq, eq ▸ hl, eq ▸ hp⟩
  · rintro (⟨ht, hl, hp⟩ | ⟨rfl, hl, hp⟩)
    · exact ⟨by omega, hl, hp⟩
    · exact ⟨Nat.lt_succ_self _, hl, hp⟩

theorem GuardAt.next {A : FullThirdMatching I} {j : Fin I.n} {g : Option ℕ}
    (h : GuardAt A π j.val g) :
    GuardAt A π (j.val + 1)
      (if 1 / 2 < I.size (π j) ∧ 3 ≤ (earlierRanks A π j.val (A.code (π j)-6)).card
       then some (g.elim (A.code (π j)-6) (max (A.code (π j)-6))) else g) := by
  let r := A.code (π j)-6
  let P := 1 / 2 < I.size (π j) ∧ 3 ≤ (earlierRanks A π j.val r).card
  change GuardAt A π (j.val + 1) (if P then some (g.elim r (max r)) else g)
  have hs : ∀ l, ProtectedBefore A π (j.val + 1) l ↔
      ProtectedBefore A π j.val l ∨ (l = j ∧ P) := protected_succ A j
  by_cases hp : P
  · rw [if_pos hp]
    have hj := (hs j).2 (Or.inr ⟨rfl, hp⟩)
    cases g with
    | none =>
      refine ⟨⟨j, hj, rfl⟩, fun l hl => ?_⟩
      rcases (hs l).1 hl with ho | ⟨rfl, _⟩
      · exact (h l ho).elim
      · exact le_rfl
    | some b =>
      have hh : (∃ l, ProtectedBefore A π j.val l ∧ A.code (π l)-6 = b) ∧
          (∀ l, ProtectedBefore A π j.val l → A.code (π l)-6 ≤ b) := h
      obtain ⟨⟨u, hu, hr⟩, hb⟩ := hh
      refine ⟨?_, fun l hl => ?_⟩
      · rcases le_total r b with hle | hle
        · exact ⟨u, (hs u).2 (Or.inl hu), hr.trans (max_eq_right hle).symm⟩
        · exact ⟨j, hj, (max_eq_left hle).symm⟩
      · rcases (hs l).1 hl with ho | ⟨rfl, _⟩
        · exact (hb l ho).trans (le_max_right _ _)
        · exact le_max_left _ _
  · simp only [if_neg hp]
    have he (l : Fin I.n) : ProtectedBefore A π (j.val + 1) l ↔ ProtectedBefore A π j.val l := by
      simp [hs, hp]
    simpa only [GuardAt, he] using h

theorem GuardAt.no_large {A : FullThirdMatching I} {j : Fin I.n} {g : Option ℕ}
    (h : GuardAt A π j.val g) (hm : I.size (π j) ≤ 1 / 2) :
    GuardAt A π (j.val + 1) g := by
  have hn : ¬ (1 / 2 < I.size (π j) ∧ 3 ≤ (earlierRanks A π j.val (A.code (π j)-6)).card) :=
    fun hh => (not_lt_of_ge hm) hh.1
  simpa only [if_neg hn] using h.next

/-- The guard test follows from actual protection. The three lower ranks are
turned into distinct earlier physical arrivals before applying protection. -/
theorem protected_rejects_rank (A : FullThirdMatching I) (h : ThirdE1Residue I π first)
    {l m : Fin I.n} (hl : ProtectedBefore A π m.val l)
    (hm : 1 / 3 < I.size (π m)) (hm' : I.size (π m) ≤ 1 / 2) :
    A.code (π l)-6 < A.code (π m) := by
  classical
  obtain ⟨T, hsub, hcard⟩ := Finset.exists_subset_card_eq hl.2.2
  let e : Fin 3 ≃ T := (Finset.equivFinOfCardEq hcard).symm
  have hprior (a : Fin 3) := Finset.mem_filter.mp (hsub (e a).property)
  choose u hu huCore huCode using fun a : Fin 3 => (hprior a).2
  have hr (a : Fin 3) : A.code (π (u a)) < A.code (π l) := by
    have hlt := Finset.mem_range.mp (hprior a).1
    rw [huCode a]
    omega
  have hlarge (a : Fin 3) : 1 / 2 < I.size (π (u a)) := by
    apply lt_of_not_ge
    intro hmed
    have hc := (A.code_medium _ (huCore a)).2 hmed
    rw [huCode a, h.sixRows] at hc
    omega
  have hi : Function.Injective u := by
    intro a b eq
    have hc : A.code (π (u a)) = A.code (π (u b)) := congrArg (fun p => A.code (π p)) eq
    rw [huCode a, huCode b] at hc
    exact e.injective (Subtype.ext (by omega))
  let L : Fin 4 → Fin I.n := Fin.cases l u
  have hL : Function.Injective L := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · intro; rfl
    · intro he
      change l = u b' at he
      exact ((ne_of_lt (hu b')) (congrArg Fin.val he.symm)).elim
    · intro he
      change u a' = l at he
      exact ((ne_of_lt (hu a')) (congrArg Fin.val he)).elim
    · intro he
      exact congrArg Fin.succ (hi he)
  have hLL (a : Fin 4) : 1 / 2 < I.size (π (L a)) := Fin.cases hl.2.1 hlarge a
  have hbefore (a : Fin 4) (ha : a ≠ 0) : L a < L 0 := by
    refine Fin.cases (fun he => (he rfl).elim) (fun b _ => hu b) a ha
  have hrank (a : Fin 4) (ha : a ≠ 0) : A.code (π (L a)) ≤ A.code (π (L 0)) := by
    refine Fin.cases (fun he => (he rfl).elim) (fun b _ => (hr b).le) a ha
  have hp := h.medium_after_protected_code_gt A L hL hLL hbefore hrank m hl.1 hm hm'
  simpa only [h.sixRows] using hp

theorem GuardAt.medium_legal {A : FullThirdMatching I} {j : Fin I.n} {g : Option ℕ}
    (hg : GuardAt A π j.val g) (h : ThirdE1Residue I π first)
    (hm : 1 / 3 < I.size (π j)) (hm' : I.size (π j) ≤ 1 / 2) :
    g.elim True (· < A.code (π j)) := by
  cases g with
  | none => trivial
  | some b =>
    obtain ⟨⟨l, hl, rfl⟩, _⟩ := hg
    exact protected_rejects_rank A h hl hm hm'

end

end BFAbsolute.Head.E1Projection
