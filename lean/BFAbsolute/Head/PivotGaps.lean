import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Defs

namespace BFAbsolute.Head.Pivot

/-- A linear word as one ordered nonnegative gap before each negative label,
followed by the final gap. All gaps, including the final one, may be empty. -/
inductive GapWord (α : Type*) where
  | last (gap : List α)
  | next (gap : List α) (negLabel : α) (rest : GapWord α)

namespace GapWord

variable {α : Type*}

/-- Insert a nonnegative label at the start of the first gap. -/
def prepend (a : α) : GapWord α → GapWord α
  | .last g => .last (a :: g)
  | .next g b r => .next (a :: g) b r

/-- Read all gaps and negative labels in their original order. -/
def assemble : GapWord α → List α
  | .last g => g
  | .next g b r => g ++ b :: r.assemble

/-- Ordered gaps, including the final one. -/
def gaps : GapWord α → List (List α)
  | .last g => [g]
  | .next g _ r => g :: r.gaps

/-- Negative labels in their order of occurrence. -/
def negativeOrder : GapWord α → List α
  | .last _ => []
  | .next _ b r => b :: r.negativeOrder

/-- Every gap label is nonnegative and every separator label is negative. -/
def Valid (neg : α → Bool) : GapWord α → Prop
  | .last g => ∀ a ∈ g, neg a = false
  | .next g b r => (∀ a ∈ g, neg a = false) ∧ neg b = true ∧ r.Valid neg

/-- The unique parse obtained by splitting just before each negative drop. -/
def split (neg : α → Bool) : List α → GapWord α
  | [] => .last []
  | a :: w => if neg a then .next [] a (split neg w) else (split neg w).prepend a

@[simp] theorem assemble_prepend (a : α) (e : GapWord α) :
    (e.prepend a).assemble = a :: e.assemble := by
  cases e <;> rfl

@[simp] theorem assemble_split (neg : α → Bool) (w : List α) :
    (split neg w).assemble = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases h : neg a <;> simp [split, h, assemble, ih]

private theorem valid_prepend {neg : α → Bool} {a : α} {e : GapWord α}
    (ha : neg a = false) (he : e.Valid neg) : (e.prepend a).Valid neg := by
  cases e <;> simp_all [prepend, Valid]

@[simp] theorem valid_split (neg : α → Bool) (w : List α) : (split neg w).Valid neg := by
  induction w with
  | nil => simp [split, Valid]
  | cons a w ih =>
    cases h : neg a
    · simpa only [split, h, Bool.false_eq_true, if_false] using valid_prepend h ih
    · simp [split, h, Valid, ih]

private theorem split_append_last (neg : α → Bool) (g : List α)
    (hg : ∀ a ∈ g, neg a = false) : split neg g = .last g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [split, hg a (by simp), if_neg (by decide), ih (fun b hb => hg b (by simp [hb]))]
    rfl

private theorem split_append_neg (neg : α → Bool) (g : List α) (b : α) (w : List α)
    (hg : ∀ a ∈ g, neg a = false) (hb : neg b = true) :
    split neg (g ++ b :: w) = .next g b (split neg w) := by
  induction g with
  | nil => simp [split, hb]
  | cons a g ih =>
    rw [List.cons_append, split, hg a (by simp), if_neg (by decide),
      ih (fun c hc => hg c (by simp [hc]))]
    rfl

@[simp] theorem split_assemble {neg : α → Bool} (e : GapWord α) (he : e.Valid neg) :
    split neg e.assemble = e := by
  induction e with
  | last g => exact split_append_last neg g he
  | next g b r ih =>
    obtain ⟨hg, hb, hr⟩ := he
    rw [assemble, split_append_neg neg g b r.assemble hg hb, ih hr]

/-- The list of gaps has one more entry than the negative order. -/
theorem gaps_length (e : GapWord α) : e.gaps.length = e.negativeOrder.length + 1 := by
  induction e with
  | last => rfl
  | next g b r ih => simp [gaps, negativeOrder, ih]

/-- The two ordered projections uniquely determine the interleaved encoding. -/
theorem eq_of_gaps_of_negativeOrder {e f : GapWord α}
    (hg : e.gaps = f.gaps) (hn : e.negativeOrder = f.negativeOrder) : e = f := by
  induction e generalizing f with
  | last g =>
    cases f with
    | last h => simpa [gaps] using hg
    | next h b r => simp [negativeOrder] at hn
  | next g b r ih =>
    cases f with
    | last h => simp [negativeOrder] at hn
    | next h c s =>
      simp only [gaps, List.cons.injEq] at hg
      simp only [negativeOrder, List.cons.injEq] at hn
      obtain ⟨rfl, hgr⟩ := hg
      obtain ⟨rfl, hnr⟩ := hn
      rw [ih hgr hnr]

/-- In the split word the negative labels are precisely the ordered negative
subsequence of the original input. -/
theorem negativeOrder_split (neg : α → Bool) (w : List α) :
    (split neg w).negativeOrder = w.filter neg := by
  have hprep (e : GapWord α) (a : α) : (e.prepend a).negativeOrder = e.negativeOrder := by
    cases e <;> rfl
  induction w with
  | nil => rfl
  | cons a w ih => cases h : neg a <;> simp [split, negativeOrder, h, hprep, ih]

/-- Concatenating the ordered gaps gives the ordered nonnegative subsequence. -/
theorem flatten_gaps_split (neg : α → Bool) (w : List α) :
    (split neg w).gaps.flatten = w.filter (fun a => !(neg a)) := by
  have hprep (e : GapWord α) (a : α) : (e.prepend a).gaps.flatten = a :: e.gaps.flatten := by
    cases e <;> rfl
  induction w with
  | nil => rfl
  | cons a w ih => cases h : neg a <;> simp [split, gaps, h, hprep, ih]

/-- Exact splitting bijection at fixed labelled inventory, including when there
are no negative labels. `Perm` preserves the inventory with multiplicity. -/
def labelledGapEquiv (neg : α → Bool) (labels : List α) :
    {w : List α // w.Perm labels} ≃ {e : GapWord α // e.Valid neg ∧ e.assemble.Perm labels} where
  toFun w := ⟨split neg w.val, valid_split neg w.val, by simpa using w.property⟩
  invFun e := ⟨e.val.assemble, e.property.2⟩
  left_inv w := Subtype.ext (assemble_split neg w.val)
  right_inv e := Subtype.ext (split_assemble e.val e.property.1)

/-- Interleaving and concatenating the two sections have the same labelled inventory. -/
theorem assemble_perm_sections (e : GapWord α) :
    e.assemble.Perm (e.gaps.flatten ++ e.negativeOrder) := by
  induction e with
  | last g => simp [assemble, gaps, negativeOrder]
  | next g b r ih =>
    simp only [assemble, gaps, List.flatten_cons, negativeOrder, List.append_assoc]
    exact (ih.cons b |>.trans List.perm_middle.symm).append_left g

private def ofSections : (gs : List (List α)) → (bs : List α) →
    gs.length = bs.length + 1 → GapWord α
  | [g], [], _ => .last g
  | g :: gs, b :: bs, h => .next g b (ofSections gs bs (by simpa using h))
  | [], _, h => False.elim (by simp at h)
  | _ :: _ :: _, [], h => False.elim (by simp at h)

private theorem ofSections_projections (gs : List (List α)) (bs : List α)
    (h : gs.length = bs.length + 1) :
    (ofSections gs bs h).gaps = gs ∧ (ofSections gs bs h).negativeOrder = bs := by
  induction bs generalizing gs with
  | nil =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      cases gs with
      | nil => exact ⟨rfl, rfl⟩
      | cons g' gs => simp at h
  | cons b bs ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      have ht : gs.length = bs.length + 1 := by simpa using h
      obtain ⟨hg, hb⟩ := ih gs ht
      simp [ofSections, gaps, negativeOrder, hg, hb]

private theorem valid_of_sections {neg : α → Bool} (e : GapWord α)
    (hg : ∀ a ∈ e.gaps.flatten, neg a = false)
    (hb : ∀ a ∈ e.negativeOrder, neg a = true) : e.Valid neg := by
  induction e with
  | last g => simpa [gaps, Valid] using hg
  | next g b r ih =>
    simp only [gaps, List.flatten_cons] at hg
    simp only [negativeOrder] at hb
    exact ⟨fun a ha => hg a (List.mem_append_left _ ha), hb b (by simp),
      ih (fun a ha => hg a (List.mem_append_right _ ha)) (fun a ha => hb a (by simp [ha]))⟩

/-- Ordered nonnegative gaps using exactly the nonnegative labels, with one
more gap than the number of negative labels in the inventory. -/
abbrev LabelledGaps (neg : α → Bool) (labels : List α) :=
  {gs : List (List α) // gs.length = (labels.filter neg).length + 1 ∧
    gs.flatten.Perm (labels.filter fun a => !(neg a))}

/-- An arbitrary order of the negative labels of the inventory. -/
abbrev NegativeOrders (neg : α → Bool) (labels : List α) :=
  {bs : List α // bs.Perm (labels.filter neg)}

private def fromProduct (neg : α → Bool) (labels : List α)
    (p : LabelledGaps neg labels × NegativeOrders neg labels) : GapWord α :=
  ofSections p.1.val p.2.val (by rw [p.1.property.1, p.2.property.length_eq])

private theorem fromProduct_projections (neg : α → Bool) (labels : List α)
    (p : LabelledGaps neg labels × NegativeOrders neg labels) :
    (fromProduct neg labels p).gaps = p.1.val ∧ (fromProduct neg labels p).negativeOrder = p.2.val :=
  ofSections_projections _ _ _

private theorem fromProduct_valid (neg : α → Bool) (labels : List α)
    (p : LabelledGaps neg labels × NegativeOrders neg labels) : (fromProduct neg labels p).Valid neg := by
  obtain ⟨hg, hb⟩ := fromProduct_projections neg labels p
  apply valid_of_sections
  · rw [hg]
    intro a ha
    have h := (List.mem_filter.mp (p.1.property.2.mem_iff.mp ha)).2
    simpa using h
  · rw [hb]
    intro a ha
    exact (List.mem_filter.mp (p.2.property.mem_iff.mp ha)).2

private def toProduct (neg : α → Bool) (labels : List α) (w : {w : List α // w.Perm labels}) :
    LabelledGaps neg labels × NegativeOrders neg labels :=
  let e := split neg w.val
  let hn := w.property.filter neg
  (⟨e.gaps, by rw [gaps_length, negativeOrder_split, hn.length_eq], by
     rw [flatten_gaps_split]; exact w.property.filter _⟩,
   ⟨e.negativeOrder, by rw [negativeOrder_split]; exact hn⟩)

/-- Exact product encoding at fixed labelled inventory. Every valid ordered gap
list can be interleaved with every negative order, with a unique resulting word. -/
def labelledGapProductEquiv (neg : α → Bool) (labels : List α) :
    {w : List α // w.Perm labels} ≃ (LabelledGaps neg labels × NegativeOrders neg labels) where
  toFun := toProduct neg labels
  invFun p := ⟨(fromProduct neg labels p).assemble, by
    have h := assemble_perm_sections (fromProduct neg labels p)
    obtain ⟨hg, hb⟩ := fromProduct_projections neg labels p
    rw [hg, hb] at h
    have hlabels := assemble_perm_sections (split neg labels)
    rw [assemble_split, flatten_gaps_split, negativeOrder_split] at hlabels
    exact h.trans ((p.1.property.2.append p.2.property).trans hlabels.symm)⟩
  left_inv w := by
    apply Subtype.ext
    have h : fromProduct neg labels (toProduct neg labels w) = split neg w.val :=
      eq_of_gaps_of_negativeOrder (fromProduct_projections neg labels (toProduct neg labels w)).1
        (fromProduct_projections neg labels (toProduct neg labels w)).2
    change (fromProduct neg labels (toProduct neg labels w)).assemble = w.val
    rw [h, assemble_split]
  right_inv p := by
    obtain ⟨hg, hb⟩ := fromProduct_projections neg labels p
    apply Prod.ext <;> apply Subtype.ext
    · change (split neg (fromProduct neg labels p).assemble).gaps = p.1.val
      rw [split_assemble _ (fromProduct_valid neg labels p), hg]
    · change (split neg (fromProduct neg labels p).assemble).negativeOrder = p.2.val
      rw [split_assemble _ (fromProduct_valid neg labels p), hb]

end GapWord

end BFAbsolute.Head.Pivot
