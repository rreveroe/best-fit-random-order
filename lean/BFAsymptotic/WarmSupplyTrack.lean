import BFAsymptotic.WarmClockPruning

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag
open scoped Classical

variable {A : Type*}

noncomputable def Action.tag (size : A → ℝ) : Action A → WarmTag
  | .regular a => role (size a)
  | _ => E

noncomputable def Action.amount (size : A → ℝ) : Action A → ℝ
  | .regular a => size a
  | .extraOpen x | .extraFill _ x => x
  | .skip => 0

/-- Touching an existing address appends the actual item's tag; addresses
neither move nor become new again. The amount and tag come from the
recorded action, not from an aggregate classification of the final box. -/
theorem replay_touch_present (size : A → ℝ) (s : Table) (e : Action A) (j : ℕ) (z : Box)
    (hd : land size s e = some j) (hz : s[j]? = some z) :
    (replay size s e)[j]? = some (put z (e.tag size) (e.amount size)) := by
  cases e with
  | regular a =>
    obtain ⟨y,hy,hput⟩ := regular_landing size s a j hd
    rw [hy,hput _ hz]
    rfl
  | extraOpen x =>
    change some s.length = some j at hd
    have he := Option.some.inj hd
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hz
    omega
  | extraFill i x =>
    change some i = some j at hd
    have he := Option.some.inj hd
    subst j
    obtain ⟨hj,hget⟩ := List.getElem?_eq_some_iff.mp hz
    simp only [replay,dif_pos hj,fill,List.getElem?_set_self hj,Action.tag,Action.amount]
    change some (put s[i] E x) = some (put z E x)
    rw [hget]
  | skip => contradiction

theorem replay_regular_lands (size : A → ℝ) (s : Table) (a : A) :
    ∃ j, land size s (.regular a) = some j := ⟨_,rfl⟩

theorem tag_not_S_of_not_small {I : Input A} {t : Clock I} (h : ¬ smallVisit I t) :
    (I.action t).tag I.size ≠ S := by
  cases he : I.action t with
  | regular a =>
    have hlt : 1/2 < I.size a := lt_of_not_ge (fun hn => h ⟨a,he,hn⟩)
    simp [Action.tag,show role (I.size a) = L from if_pos hlt]
  | extraOpen x => simp [Action.tag]
  | extraFill j x => simp [Action.tag]
  | skip => simp [Action.tag]

/-- The actual box at an earlier address persists, with the same old flag
and a prefix of its later tag record. This works across arbitrary external
moves and does not require separation of the old loads. -/
theorem track_box (I : Input A) (lo hi j : ℕ) (h : lo ≤ hi) (base : Box)
    (hbase : (I.frame lo)[j]? = some base) :
    ∃ z tail, (I.frame hi)[j]? = some z ∧ z.log.old = base.log.old ∧ z.log.tags = base.log.tags ++ tail := by
  induction hi with
  | zero =>
    have he : lo = 0 := by omega
    subst lo
    exact ⟨base,[],hbase,rfl,by simp⟩
  | succ hi ih =>
    by_cases he : lo = hi+1
    · subst lo
      exact ⟨base,[],hbase,rfl,by simp⟩
    · obtain ⟨p,tail,hp,ho,htag⟩ := ih (by omega)
      by_cases hd : I.dest hi = some j
      · let e := I.action hi
        have hr : (I.frame (hi+1))[j]? = some (put p (e.tag I.size) (e.amount I.size)) :=
          replay_touch_present I.size (I.frame hi) e j p hd hp
        exact ⟨_, tail ++ [e.tag I.size],hr,ho,by simp [put,htag,List.append_assoc]⟩
      · have heq : (I.frame (hi+1))[j]? = (I.frame hi)[j]? := replay_untouched _ _ _ _ hd
        exact ⟨p,tail,heq.trans hp,ho,htag⟩

end BFAsymptotic.WarmClock
