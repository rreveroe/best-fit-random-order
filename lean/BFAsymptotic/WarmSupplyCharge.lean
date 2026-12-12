import BFAsymptotic.WarmSupplyTrack

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmSlots WarmTag
open scoped Classical

variable {A : Type*}

private theorem book_large (b : WarmBin) : (warmBinTotals b).large = b.tags.count L := by
  rcases b with ⟨old,xs⟩
  cases old with
  | true => rfl
  | false =>
    cases xs with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as with
      | nil => simp [warmBinTotals]
      | cons c cs => cases c <;> simp [warmBinTotals]

private theorem large_drop_internal (b : WarmBin) (pre tail : List WarmTag)
    (hL : b.tags.count L ≤ 1) (hx : b.tags = pre ++ L :: tail) (hpre : b.old = true ∨ pre ≠ []) :
    0 < b.removedLarge := by
  have hpos : 0 < b.tags.count L := by simp [hx,List.count_append]
  rw [WarmBin.removedLarge,book_large]
  have hz : b.keptLarge = 0 := by
    cases ho : b.old with
    | true => simp [WarmBin.keptLarge,ho]
    | false =>
      have hn : pre ≠ [] := by simpa [ho] using hpre
      cases pre with
      | nil => exact (hn rfl).elim
      | cons r rs =>
        cases r with
        | L => simp [hx,List.count_append] at hL
        | S => simp [WarmBin.keptLarge,ho,hx]
        | E => simp [WarmBin.keptLarge,ho,hx]
  rwa [hz,Nat.sub_zero]

private theorem large_drop_foul (b : WarmBin) (r : WarmTag) (tail : List WarmTag)
    (hx : b.tags = L :: r :: tail) (hr : r ≠ S) : 0 < b.removedLarge := by
  cases r with
  | S => exact (hr rfl).elim
  | L => simp [WarmBin.removedLarge,book_large,WarmBin.keptLarge,WarmBin.keepTail,hx]
  | E => simp [WarmBin.removedLarge,book_large,WarmBin.keptLarge,WarmBin.keepTail,hx]

private theorem pair_drop_foul (b : WarmBin) (r : WarmTag) (tail : List WarmTag)
    (ho : b.old = false) (hx : b.tags = S :: S :: r :: tail) (hr : r ≠ S) : 0 < b.removedPair := by
  cases r with
  | S => exact (hr rfl).elim
  | L => simp [WarmBin.removedPair,WarmBin.keptPair,WarmBin.keepTail,warmBinTotals,ho,hx]
  | E => simp [WarmBin.removedPair,WarmBin.keptPair,WarmBin.keepTail,warmBinTotals,ho,hx]

private theorem first_foul {I : Input A} {b : Clock I} (hb : Birth I b) (hr : ¬ Retained I b) :
    ∃ t, Next I b t ∧ ¬ smallVisit I t := by
  by_contra! h
  exact hr ⟨hb,h⟩

private theorem foul_final_box {I : Input A} {b : Clock I} {j : ℕ} {z : Box}
    (hb : Birth I b) (hj : I.dest b = some j) (hz : (I.frame (b.val+1))[j]? = some z)
    (hr : ¬ Retained I b) :
    ∃ q r tail, (I.frame I.n)[j]? = some q ∧ q.log.old = z.log.old ∧
      q.log.tags = z.log.tags ++ r :: tail ∧ r ≠ S := by
  obtain ⟨t,hn,hnS⟩ := first_foul hb hr
  obtain ⟨d,z',hd,_,hz',ht'⟩ := same_until_first hb hn
  have he : d = j := Option.some.inj (hd.symm.trans hj)
  subst d
  have hzEq : z' = z := Option.some.inj (hz'.symm.trans hz)
  subst z'
  have ht := hn.2.1.trans hj
  let e := I.action t.val
  let y := put z (e.tag I.size) (e.amount I.size)
  have hy : (I.frame (t.val+1))[j]? = some y := replay_touch_present I.size (I.frame t.val) e j z ht ht'
  obtain ⟨q,tail,hq,ho,htag⟩ := track_box I (t.val+1) I.n j (Nat.succ_le_of_lt t.isLt) y hy
  exact ⟨q,e.tag I.size,tail,hq,ho,by simpa [y,put,List.append_assoc] using htag,tag_not_S_of_not_small hnS⟩

private theorem large_after (I : Input A) (hl : I.Legal) {b : Clock I} {a : A} (ha : I.action b = .regular a)
    (hsize : 1/2 < I.size a) : ∃ j q pre, I.dest b = some j ∧
      (I.frame (b.val+1))[j]? = some q ∧ q.log.tags = pre ++ [L] ∧
      (¬ LargeBirth I b → q.log.old = true ∨ pre ≠ []) := by
  have hr : role (I.size a) = L := if_pos hsize
  cases ht : target (loads (I.frame b.val)) (I.size a) with
  | none =>
    have hd : I.dest b = some (I.frame b.val).length := by simp [Input.dest,ha,land,ht]
    have hb : LargeBirth I b := ⟨a,ha,hsize,hd⟩
    exact ⟨_,⟨I.size a,false,[L]⟩,[],hd,by simp [Input.frame,ha,replay,ht,openBin,hr],rfl,fun h => (h hb).elim⟩
  | some i =>
    have hi : i.val < (I.frame b.val).length := by simpa [loads] using i.isLt
    let z := (I.frame b.val).get ⟨i.val,hi⟩
    have hz : (I.frame b.val)[i.val]? = some z := by simp [z,hi]
    have hd : I.dest b = some i.val := by simp [Input.dest,ha,land,ht]
    have htouch : (I.frame (b.val+1))[i.val]? = some (put z L (I.size a)) := by
      have h := replay_touch_present I.size (I.frame b.val) (I.action b.val) i.val z hd hz
      simpa only [Input.frame,ha,Action.tag,Action.amount,hr] using h
    refine ⟨i.val,_,z.log.tags,hd,htouch,rfl,fun _ => ?_⟩
    cases hol : z.log.old with
    | true => exact Or.inl hol
    | false => exact Or.inr ((I.frame_legal hl b.val b.isLt.le ⟨i.val,hi⟩).2.2.2.2 hol)

private theorem large_birth_box {I : Input A} {b : Clock I} (h : LargeBirth I b) :
    ∃ j z, I.dest b = some j ∧ (I.frame (b.val+1))[j]? = some z ∧ z.log.tags = [L] := by
  obtain ⟨a,ha,hs,hj⟩ := h
  have hr : role (I.size a) = L := if_pos hs
  have ht : target (loads (I.frame b.val)) (I.size a) = none := by
    cases ht : target (loads (I.frame b.val)) (I.size a) with
    | none => rfl
    | some i =>
      have hi : i.val < (I.frame b.val).length := by simpa [loads] using i.isLt
      simp only [Input.dest,ha,land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hj
      omega
  exact ⟨_,⟨I.size a,false,[L]⟩,hj,by simp [Input.frame,ha,replay,ht,openBin,hr],rfl⟩

private theorem pair_birth_box {I : Input A} {b : Clock I} (h : PairBirth I b) :
    ∃ j z, I.dest b = some j ∧ (I.frame (b.val+1))[j]? = some z ∧ z.log.old = false ∧ z.log.tags = [S,S] := by
  obtain ⟨a,j,z,ha,hj,hz,hs⟩ := h
  have hd : land I.size (I.frame b.val) (.regular a) = some j := by simpa only [Input.dest,ha.1] using hj
  have hr : role (I.size a) = S := if_neg (not_lt_of_ge ha.2)
  obtain ⟨q,hq,hput⟩ := regular_landing I.size (I.frame b.val) a j hd
  refine ⟨j,q,hj,by simpa only [Input.frame,ha.1] using hq,?_⟩
  rw [hput _ hz]
  simp [put,hr,hs.1,hs.2]

private theorem legal_at_record {s : Table} {j : ℕ} {z : Box} (hs : Legal s) (h : s[j]? = some z) : Valid z := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp h
  change s.get ⟨j,hj⟩ = z at he
  exact he ▸ hs ⟨j,hj⟩

private theorem large_release_drop (I : Input A) (hl : I.Legal) {b : Clock I}
    (h : LargeRelease I b) (hr : ¬ Retained I b) :
    ∃ j q, I.dest b = some j ∧ (I.frame I.n)[j]? = some q ∧ 0 < q.log.removedLarge := by
  by_cases hb : LargeBirth I b
  · obtain ⟨j,z,hj,hz,htags⟩ := large_birth_box hb
    obtain ⟨q,r,tail,hq,_,he,hn⟩ := foul_final_box (Or.inl hb) hj hz hr
    rw [htags] at he
    exact ⟨j,q,hj,hq,large_drop_foul q.log r tail he hn⟩
  · obtain ⟨a,ha,hs⟩ := h
    obtain ⟨j,z,pre,hj,hz,htag,hpre⟩ := large_after I hl ha hs
    obtain ⟨q,tail,hq,ho,htags⟩ := track_box I (b.val+1) I.n j (Nat.succ_le_of_lt b.isLt) z hz
    have hL := (legal_at_record (I.frame_legal hl I.n le_rfl) hq).2.2.1
    have hx : q.log.tags = pre ++ L :: tail := by simp [htags,htag,List.append_assoc]
    have hpre' : q.log.old = true ∨ pre ≠ [] := by rw [ho]; exact hpre hb
    exact ⟨j,q,hj,hq,large_drop_internal q.log pre tail hL hx hpre'⟩

private theorem pair_release_drop (I : Input A) {b : Clock I}
    (h : PairBirth I b) (hr : ¬ Retained I b) :
    ∃ j q, I.dest b = some j ∧ (I.frame I.n)[j]? = some q ∧ 0 < q.log.removedPair := by
  obtain ⟨j,z,hj,hz,ho,htags⟩ := pair_birth_box h
  obtain ⟨q,r,tail,hq,ho',he,hn⟩ := foul_final_box (Or.inr h) hj hz hr
  rw [htags] at he
  exact ⟨j,q,hj,hq,pair_drop_foul q.log r tail (ho'.trans ho) he hn⟩

private theorem large_landing_unique (I : Input A) (hl : I.Legal) {b c : Clock I}
    (hb : LargeRelease I b) (hc : LargeRelease I c) (he : I.dest b = I.dest c) : b = c := by
  have no_order {b c : Clock I} (hb : LargeRelease I b) (hc : LargeRelease I c)
      (he : I.dest b = I.dest c) (hlt : b < c) : False := by
    obtain ⟨a,ha,hs⟩ := hb
    obtain ⟨d,hd,hdsize⟩ := hc
    obtain ⟨j,z,pre,hj,hz,htags,_⟩ := large_after I hl ha hs
    obtain ⟨q,rs,hq,_,hqtags⟩ := track_box I (b.val+1) c.val j hlt z hz
    have hc' : land I.size (I.frame c.val) (.regular d) = some j := by
      simpa only [Input.dest,hd] using he.symm.trans hj
    obtain ⟨y,hy,hput⟩ := regular_landing I.size (I.frame c.val) d j hc'
    have hafter : (I.frame (c.val+1))[j]? = some y := by simpa only [Input.frame,hd] using hy
    have hL := (legal_at_record (I.frame_legal hl _ (Nat.succ_le_of_lt c.isLt)) hafter).2.2.1
    rw [hput _ hq] at hL
    have hrole : role (I.size d) = L := if_pos hdsize
    simp [put,hqtags,htags,hrole,List.count_append] at hL
    omega
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (no_order hb hc he) (no_order hc hb he.symm)

private theorem pair_landing_unique (I : Input A) {b c : Clock I}
    (hb : PairBirth I b) (hc : PairBirth I c) (he : I.dest b = I.dest c) : b = c := by
  have no_order {b c : Clock I} (hb : PairBirth I b) (hc : PairBirth I c)
      (he : I.dest b = I.dest c) (hlt : b < c) : False := by
    obtain ⟨j,z,hj,hz,_,htag⟩ := pair_birth_box hb
    obtain ⟨_,d,p,_,hd,hp,hs⟩ := hc
    have heq := Option.some.inj (hj.symm.trans (he.trans hd))
    subst d
    obtain ⟨q,tail,hq,_,htags⟩ := track_box I (b.val+1) c.val j hlt z hz
    have heq := Option.some.inj (hq.symm.trans hp)
    subst p
    have hc' : [S] = [S,S] ++ tail := hs.2.symm.trans (htag ▸ htags)
    have hlen := congrArg List.length hc'
    simp at hlen
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (no_order hb hc he) (no_order hc hb he.symm)

abbrev DeletedRelease (I : Input A) := {b : Clock I // b ∈ fullPool I ∧ b ∉ poolBefore I 0}

private noncomputable def finalLog (I : Input A) (j : Fin (I.frame I.n).length) : WarmBin := ((I.frame I.n).get j).log

private abbrev DropCredits (I : Input A) :=
  (Σ j : Fin (I.frame I.n).length, Fin (finalLog I j).removedLarge) ⊕
  (Σ j : Fin (I.frame I.n).length, Fin (finalLog I j).removedPair)

private def at_credit (I : Input A) (b : Clock I) : DropCredits I → Prop
  | .inl c => LargeRelease I b ∧ I.dest b = some c.1.val
  | .inr c => PairBirth I b ∧ I.dest b = some c.1.val

private theorem credit_for_release (I : Input A) (hl : I.Legal) (b : DeletedRelease I) :
    ∃ c, at_credit I b.val c := by
  have hr : ¬ Retained I b.val := fun h => b.property.2 ((mem_poolBefore 0 _).mpr ⟨h,fun _ hh => by omega⟩)
  rcases (Finset.mem_filter.mp b.property.1).2 with h | h
  · obtain ⟨j,q,hj,hq,hpos⟩ := large_release_drop I hl h hr
    obtain ⟨hj',he⟩ := List.getElem?_eq_some_iff.mp hq
    let i : Fin (I.frame I.n).length := ⟨j,hj'⟩
    have hp : 0 < (finalLog I i).removedLarge := by
      change 0 < (I.frame I.n)[j].log.removedLarge
      rw [he]
      exact hpos
    exact ⟨.inl ⟨i,⟨0,hp⟩⟩,h,hj⟩
  · obtain ⟨j,q,hj,hq,hpos⟩ := pair_release_drop I h hr
    obtain ⟨hj',he⟩ := List.getElem?_eq_some_iff.mp hq
    let i : Fin (I.frame I.n).length := ⟨j,hj'⟩
    have hp : 0 < (finalLog I i).removedPair := by
      change 0 < (I.frame I.n)[j].log.removedPair
      rw [he]
      exact hpos
    exact ⟨.inr ⟨i,⟨0,hp⟩⟩,h,hj⟩

/-- Every discarded release gets a distinct per-bin ledger credit of
the correct birth kind. Two releases in the same credit type cannot
reuse a physical address. -/
theorem deleted_supply_book (I : Input A) (hl : I.Legal) :
    (deletedSlots I).length ≤ ((book (I.frame I.n)).map (fun b => b.removedLarge+b.removedPair)).sum := by
  let f (b : DeletedRelease I) := Classical.choose (credit_for_release I hl b)
  have hf (b : DeletedRelease I) : at_credit I b.val (f b) := Classical.choose_spec (credit_for_release I hl b)
  have hi : Function.Injective f := by
    intro b c he
    have hb := hf b
    have hc := hf c
    rw [← he] at hc
    apply Subtype.ext
    cases h : f b with
    | inl j =>
      rw [h] at hb hc
      exact large_landing_unique I hl hb.1 hc.1 (hb.2.trans hc.2.symm)
    | inr j =>
      rw [h] at hb hc
      exact pair_landing_unique I hb.1 hc.1 (hb.2.trans hc.2.symm)
  have h := Fintype.card_le_of_injective f hi
  have hdel : (deletedSlots I).length = Fintype.card (DeletedRelease I) := by
    unfold deletedSlots DeletedRelease
    rw [Finset.length_toList,Fintype.card_subtype]
    apply congrArg Finset.card
    ext u
    simp
  rw [hdel]
  refine h.trans_eq ?_
  simp only [DropCredits,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,← Finset.sum_add_distrib,book,List.map_map]
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map (I.frame I.n) ((fun b => b.removedLarge+b.removedPair) ∘ Box.log)

/-- Physical deletion charge for the actual full LS/SS comparison graph.
The only matching premise describes the *comparison* one wants to bound;
no pruning schedule or charge estimate is a caller hypothesis. -/
theorem full_comparison_le_gain_add_noise (I : Input A) (hl : I.Legal) (m u : ℕ)
    (htrace : Segment (beginWith I.initial) (I.frame I.n) m u)
    (k : ℕ) (h : Schedule (fullSlots I) (fullPool I) (allRequests I 0 I.n) k) :
    k ≤ (warmTotals (book (I.frame I.n))).gain + u := by
  obtain ⟨_,_,hd,_,_,_,_⟩ := actual_slot_charge I.initial (I.frame I.n) m u hl.1 htrace
  have hz := full_comparison_le_W_add_deleted I hl k h
  have hdel := deleted_supply_book I hl
  unfold WarmTotals.gain
  omega

def Action.ordinary : Action A → ℕ
  | .regular _ => 1
  | _ => 0

def Input.regularCount (I : Input A) : ℕ → ℕ
  | 0 => 0
  | t+1 => I.regularCount t + (I.action t).ordinary

def Input.extraCount (I : Input A) : ℕ → ℕ
  | 0 => 0
  | t+1 => I.extraCount t + (1-(I.action t).ordinary)

private theorem replay_exact_counts (size : A → ℝ) (s : Table) (e : Action A) (h : e.Legal size s) :
    Move s (replay size s e) e.ordinary (1-e.ordinary) := by
  cases e with
  | regular a =>
    cases ht : target (loads s) (size a) with
    | none => simpa only [replay,ht,Action.ordinary,Nat.sub_self] using Move.normalOpen s (size a) h.1 h.2 ht
    | some i =>
      let j : Fin s.length := ⟨i.val,by simpa [loads] using i.isLt⟩
      have he : idx s j = i := Fin.ext rfl
      simpa only [replay,ht,Action.ordinary,Nat.sub_self] using
        Move.normalFill s j (size a) h.1 h.2 (by rw [he]; exact ht)
  | extraOpen x => exact .extraOpen s x h.1 h.2
  | extraFill j x =>
    obtain ⟨hj,hx,hc⟩ := h
    simpa only [replay,dif_pos hj,Action.ordinary,Nat.sub_zero] using Move.extraFill s ⟨j,hj⟩ x hx hc
  | skip => exact .skip s

theorem clock_segment_exact (I : Input A) (hl : I.Legal) (t : ℕ) (ht : t ≤ I.n) :
    Segment (beginWith I.initial) (I.frame t) (I.regularCount t) (I.extraCount t) := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    exact .snoc (ih (by omega)) (replay_exact_counts I.size (I.frame t) (I.action t) (hl.2 t (by omega)))

/-- Completed deterministic warm matching bound. Both the deletion costs
and the comparison against the physical greedy schedule are produced
from the replay. External skips are allowed in the action budget. -/
theorem clock_matching_charge (I : Input A) (hl : I.Legal) (u k : ℕ) (hu : I.extraCount I.n ≤ u)
    (h : Schedule (fullSlots I) (fullPool I) (allRequests I 0 I.n) k) :
    k ≤ (warmTotals (book (I.frame I.n))).gain + u := by
  have hbound := full_comparison_le_gain_add_noise I hl (I.regularCount I.n) (I.extraCount I.n)
    (clock_segment_exact I hl I.n le_rfl) k h
  omega

end BFAsymptotic.WarmClock
