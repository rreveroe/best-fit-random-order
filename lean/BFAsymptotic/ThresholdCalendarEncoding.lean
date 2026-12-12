import BFAsymptotic.ThresholdMaskedBlockBudget

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Parse the physical block into immutable tokens. A gap token is a
fixed erased label, a middle token is a fixed retained interference, and
an ordinary token is a free wide position. -/
inductive BandToken where
  | gap (x : ℝ)
  | middle (x : ℝ)
  | ordinary

def parseBand : List BandToken → List (List ℝ × Option ℝ) × List ℝ
  | [] => ([],[])
  | .middle x::xs => ( ([],some x)::(parseBand xs).1, (parseBand xs).2 )
  | .ordinary::xs => ( ([],none)::(parseBand xs).1, (parseBand xs).2 )
  | .gap x::xs => match (parseBand xs).1 with
    | [] => ([], x::(parseBand xs).2)
    | (g,o)::ys => ((x::g,o)::ys,(parseBand xs).2)

def emitTokens (xs : List BandToken) (a : List ℝ) : List ℝ :=
  match xs with
  | [] => []
  | .gap x::xs | .middle x::xs => x::emitTokens xs a
  | .ordinary::xs => a.head?.getD 0 :: emitTokens xs a.tail

def expandBand (rows : List (List ℝ × Option ℝ)) (a : List ℝ) : List ℝ :=
  match rows with
  | [] => []
  | (g,some x)::rs => g++[x]++expandBand rs a
  | (g,none)::rs => g++[a.head?.getD 0]++expandBand rs a.tail

/-- The original word is restored exactly, without looking at values
that fill the ordinary coordinates. The tail consists of the final gap. -/
theorem band_parse_roundtrip (xs : List BandToken) (a : List ℝ) :
    expandBand (parseBand xs).1 a ++ (parseBand xs).2 = emitTokens xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | gap x =>
      cases h : (parseBand xs).1 with
      | nil => simpa only [parseBand,h,expandBand,emitTokens,List.nil_append] using congrArg (List.cons x) (ih a)
      | cons r rs =>
        obtain ⟨g,o⟩ := r
        cases o <;> simpa only [parseBand,h,expandBand,emitTokens,List.cons_append] using congrArg (List.cons x) (ih a)
    | middle x => simpa only [parseBand,expandBand,emitTokens,List.nil_append,List.singleton_append,List.cons_append] using congrArg (List.cons x) (ih a)
    | ordinary =>
      simpa only [parseBand,expandBand,emitTokens,List.nil_append,List.singleton_append,List.cons_append] using congrArg (List.cons (a.head?.getD 0)) (ih a.tail)

/-- Number of labeled ordinary positions is unchanged by erasing gaps. -/
theorem parseBand_ordinary_count (xs : List BandToken) :
    ((parseBand xs).1.filter (fun r => r.2.isNone)).length = (xs.filter (fun x => match x with | .ordinary => true | _ => false)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | gap x =>
      cases h : (parseBand xs).1 with
      | nil => simpa only [h,parseBand,List.filter_cons,List.filter_nil] using ih
      | cons r rs =>
        obtain ⟨g,o⟩ := r
        cases o <;> simpa [parseBand,h] using ih
    | middle x => simpa [parseBand] using ih
    | ordinary => simpa [parseBand] using congrArg (fun n : ℕ => n+1) ih

abbrev BandRows := List (List ℝ × Option ℝ)

def normalRows (rows : BandRows) : Finset (Fin rows.length) := Finset.univ.filter (fun j => (rows.get j).2.isNone = true)

def middleRows (rows : BandRows) : Finset (Fin rows.length) := (normalRows rows)ᶜ

theorem rowCount (rows : BandRows) : (normalRows rows).card+(middleRows rows).card = rows.length := by
  have h := Finset.card_add_card_compl (normalRows rows)
  simpa only [middleRows,Fintype.card_fin] using h

/-- The reified warm calendar for a list of masked physical rows. Bounds
on its gap and middle sizes are inherited directly from the row lists. -/
def calendarOfRows (rows : BandRows) : BandCalendar (normalRows rows).card (middleRows rows).card := by
  let A := normalRows rows
  let B := middleRows rows
  let e := A.orderIsoOfFin rfl
  let f := B.orderIsoOfFin rfl
  let h : ↥B ≃ {i : Fin rows.length // i ∉ A} := Equiv.subtypeEquivRight (fun i => Finset.mem_compl)
  let g : (↥A ⊕ ↥B) ≃ Fin rows.length := (Equiv.sumCongr (Equiv.refl _) h).trans (Equiv.sumCompl (fun i : Fin rows.length => i ∈ A))
  let K := ((Equiv.sumCongr e.toEquiv f.toEquiv).trans g).trans (finCongr (rowCount rows).symm)
  refine ⟨K,?_,fun j => (rows.get (Fin.cast (rowCount rows) j)).1,
    fun j => (rows.get (f j).val).2.getD 0⟩
  intro i j hij
  have hh := e.strictMono hij
  change (e i).val < (e j).val at hh
  exact hh

theorem calendarOfRows_gap (rows : BandRows) (i : Fin ((normalRows rows).card+(middleRows rows).card)) :
    (calendarOfRows rows).gaps i = (rows.get (Fin.cast (rowCount rows) i)).1 := rfl

/-- Exact replay equality for the restored row stream, prior to any
conditioning. Ordinary coordinates are evaluated from the supplied
word; all other sizes are fixed by the skeleton. -/
theorem calendarOfRows_expanded (rows : BandRows) (size : Fin (normalRows rows).card → ℝ)
    (w : Fin (normalRows rows).card → Fin (normalRows rows).card) (n : ℕ) :
    (calendarOfRows rows).expanded size w n =
      ((List.ofFn (fun j : Fin ((normalRows rows).card+(middleRows rows).card) =>
        (calendarOfRows rows).gaps j ++ [(calendarOfRows rows).physicalItem size w j])).take n).flatten := by
  let D := calendarOfRows rows
  let L := List.ofFn (fun j : Fin ((normalRows rows).card+(middleRows rows).card) => D.gaps j ++ [D.physicalItem size w j])
  change D.expanded size w n = (L.take n).flatten
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < (normalRows rows).card+(middleRows rows).card
    · have hn : n < L.length := by simpa [L] using h
      rw [BandCalendar.expanded,dif_pos h,ih,List.take_succ_eq_append_getElem hn,List.flatten_append]
      simp only [L,List.getElem_ofFn,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    · have hn : L.length ≤ n := by simpa [L] using Nat.le_of_not_gt h
      rw [BandCalendar.expanded,dif_neg h,ih,List.take_of_length_le hn,List.take_of_length_le (hn.trans (Nat.le_succ n))]

end
end BFAsymptotic
