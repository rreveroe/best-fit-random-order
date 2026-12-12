import BFAsymptotic.WarmLoggedSeed

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag

universe v
variable {A : Type v}

/-- Count every actual action, including an external skip, on the same clock.
The label is attached only to a regular arrival. An external action is
already the action chosen by the policy on this history. -/
inductive Action (A : Type v) where
  | regular (a : A)
  | extraOpen (x : ℝ)
  | extraFill (bin : ℕ) (x : ℝ)
  | skip

/-- No external index may refer to an absent box. No condition relates the
loads of different old boxes. -/
def Action.Legal (size : A → ℝ) (s : Table) : Action A → Prop
  | .regular a => 0 < size a ∧ size a ≤ 1
  | .extraOpen x => 0 < x ∧ x ≤ 1
  | .extraFill j x => ∃ h : j < s.length, 0 < x ∧ s[j].load+x ≤ 1
  | .skip => True

noncomputable def land (size : A → ℝ) (s : Table) : Action A → Option ℕ
  | .regular a => some (((target (loads s) (size a)).map Fin.val).getD s.length)
  | .extraOpen _ => some s.length
  | .extraFill j _ => some j
  | .skip => none

/-- A record update, not an alternative BF rule. Both the destination
of a regular item and the permission to append come from `target`. -/
noncomputable def replay (size : A → ℝ) (s : Table) : Action A → Table
  | .regular a => match target (loads s) (size a) with
      | none => openBin s (role (size a)) (size a)
      | some j => fill s ⟨j.val,by simpa [loads] using j.isLt⟩ (role (size a)) (size a)
  | .extraOpen x => openBin s E x
  | .extraFill j x => if h : j < s.length then fill s ⟨j,h⟩ E x else s
  | .skip => s

theorem replay_move (size : A → ℝ) (s : Table) (e : Action A) (h : e.Legal size s) :
    ∃ m u, Move s (replay size s e) m u := by
  cases e with
  | regular a =>
    obtain ⟨hp,hc⟩ := h
    cases ht : target (loads s) (size a) with
    | none => exact ⟨1,0,by simpa only [replay,ht] using Move.normalOpen s (size a) hp hc ht⟩
    | some j =>
      let i : Fin s.length := ⟨j.val,by simpa [loads] using j.isLt⟩
      have he : idx s i = j := Fin.ext rfl
      have hm := Move.normalFill s i (size a) hp hc (by rw [he]; exact ht)
      exact ⟨1,0,by simpa only [replay,ht] using hm⟩
  | extraOpen x => exact ⟨0,1,.extraOpen s x h.1 h.2⟩
  | extraFill j x =>
    obtain ⟨hi,hx,hc⟩ := h
    exact ⟨0,1,by simpa only [replay,dif_pos hi] using Move.extraFill s ⟨j,hi⟩ x hx hc⟩
  | skip => exact ⟨0,1,.skip s⟩

/-- The supplied word is the actual chronological action sequence; all
initial, size and capacity hypotheses merely express legality of that
sequence. No history, destination, or matching is a caller-provided field. -/
structure Input (A : Type v) where
  n : ℕ
  initial : State
  size : A → ℝ
  action : ℕ → Action A

noncomputable def Input.frame (I : Input A) : ℕ → Table
  | 0 => beginWith I.initial
  | t+1 => replay I.size (I.frame t) (I.action t)

def Input.Legal (I : Input A) : Prop :=
  (∀ x ∈ I.initial, 0 ≤ x ∧ x ≤ 1) ∧
    ∀ t < I.n, (I.action t).Legal I.size (I.frame t)

/-- Distinct regular labels, regardless of how many external actions are
interleaved. This is a property of the input word, not of the matching. -/
def Input.Distinct (I : Input A) : Prop := ∀ i j : Fin I.n, ∀ a,
  I.action i = .regular a → I.action j = .regular a → i = j

noncomputable def Input.dest (I : Input A) (t : ℕ) : Option ℕ := land I.size (I.frame t) (I.action t)

theorem Input.prefix_segment (I : Input A) (h : I.Legal) (t : ℕ) (ht : t ≤ I.n) :
    ∃ m u, Segment (beginWith I.initial) (I.frame t) m u := by
  induction t with
  | zero => exact ⟨0,0,.refl _⟩
  | succ t ih =>
    obtain ⟨m,u,hp⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨a,b,hm⟩ := replay_move I.size (I.frame t) (I.action t) (h.2 t (by omega))
    exact ⟨m+a,u+b,.snoc hp hm⟩

theorem Input.frame_legal (I : Input A) (h : I.Legal) (t : ℕ) (ht : t ≤ I.n) : WarmLogged.Legal (I.frame t) := by
  obtain ⟨_,_,hs⟩ := I.prefix_segment h t ht
  exact hs.legal (legal_beginWith _ h.1)

/-- A box at an untouched physical index has exactly the same record
across this original-clock tick. -/
theorem replay_untouched (size : A → ℝ) (s : Table) (e : Action A) (j : ℕ)
    (hd : land size s e ≠ some j) : (replay size s e)[j]? = s[j]? := by
  cases e with
  | regular a =>
    cases ht : target (loads s) (size a) with
    | none =>
      simp only [land,ht,Option.map_none,Option.getD_none] at hd
      have hd' : s.length ≠ j := fun h => hd (congrArg some h)
      by_cases hj : j < s.length
      · simp only [replay,ht,openBin,List.getElem?_append_left hj]
      · have hj' : s.length+1 ≤ j := by omega
        simp [replay,ht,openBin,hj',show s.length ≤ j by omega]
    | some i =>
      simp only [land,ht,Option.map_some,Option.getD_some] at hd
      have hd' : i.val ≠ j := fun h => hd (congrArg some h)
      simp [replay,ht,fill,List.getElem?_set_ne hd']
  | extraOpen x =>
    change some s.length ≠ some j at hd
    have hd' : s.length ≠ j := fun h => hd (congrArg some h)
    by_cases hj : j < s.length
    · simp only [replay,openBin,List.getElem?_append_left hj]
    · have hj' : s.length+1 ≤ j := by omega
      simp [replay,openBin,hj',show s.length ≤ j by omega]
  | extraFill i x =>
    change some i ≠ some j at hd
    have hd' : i ≠ j := fun h => hd (congrArg some h)
    by_cases hi : i < s.length
    · simp [replay,dif_pos hi,fill,List.getElem?_set_ne hd']
    · simp [replay,dif_neg hi]
  | skip => rfl

/-- Between birth and the first later touch, neither load nor the tag
record of that bin changes, even across external actions elsewhere. -/
theorem Input.untouched (I : Input A) (lo hi j : ℕ) (hle : lo ≤ hi)
    (ht : ∀ t, lo ≤ t → t < hi → I.dest t ≠ some j) :
    (I.frame hi)[j]? = (I.frame lo)[j]? := by
  induction hi with
  | zero =>
    have he : lo = 0 := by omega
    rw [he]
  | succ hi ih =>
    by_cases he : lo = hi+1
    · rw [he]
    · have h₁ : lo ≤ hi := by omega
      rw [Input.frame, replay_untouched _ _ _ _ (ht hi h₁ (by omega))]
      exact ih h₁ (fun t hlo hhi => ht t hlo (by omega))

/-- At the landing of a regular item the new box exists, and, if the
index was already present, its load increases by the actual item size. -/
theorem regular_landing (size : A → ℝ) (s : Table) (a : A) (j : ℕ)
    (hd : land size s (.regular a) = some j) :
    ∃ b, (replay size s (.regular a))[j]? = some b ∧
      (∀ before, s[j]? = some before → b = put before (role (size a)) (size a)) := by
  cases ht : target (loads s) (size a) with
  | none =>
    simp only [land,ht,Option.map_none,Option.getD_none,Option.some.injEq] at hd
    subst j
    refine ⟨⟨size a,false,[role (size a)]⟩,by simp [replay,ht,openBin],fun before hb => ?_⟩
    simp at hb
  | some i =>
    simp only [land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hd
    subst j
    let k : Fin s.length := ⟨i.val,by simpa [loads] using i.isLt⟩
    refine ⟨put (s.get k) (role (size a)) (size a),?_,?_⟩
    · simp only [replay,ht,fill]
      exact List.getElem?_set_self k.isLt
    · intro before hb
      obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp hb
      change s.get k = before at he
      rw [he]

end BFAsymptotic.WarmClock
