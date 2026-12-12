import BFAsymptotic.NodeFastCheck

namespace BFAsymptotic.ExactNode
open TierKey

/-- Each key remembers at most one outer layer. This is the support
that may split an outer arrival interval. -/
def recordedLayer : TierKey → Option Tier
  | .mixed i | .outerPair i | .single (.small (.outer i)) | .single (.large i) => some i
  | _ => none

def liveLayers (u : List TierKey) : List Tier := u.filterMap recordedLayer

def sameCell (u : List TierKey) (r s : Tier) : Prop :=
  ∀ i ∈ liveLayers u, (r < i ↔ s < i) ∧ (i < r ↔ i < s)

def sameCellOK (u : List TierKey) (r s : Tier) : Bool :=
  (liveLayers u).all fun i => (decide (r < i) == decide (s < i)) && (decide (i < r) == decide (i < s))

theorem same_cell_sound {u : List TierKey} {r s : Tier} (h : sameCellOK u r s = true) : sameCell u r s := by
  intro i hi
  have hh := List.all_eq_true.mp h i hi
  have hp : decide (r < i) = decide (s < i) := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
  have hq : decide (i < r) = decide (i < s) := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2
  exact ⟨⟨fun he => of_decide_eq_true (hp ▸ decide_eq_true he),
    fun he => of_decide_eq_true (hp.symm ▸ decide_eq_true he)⟩,
    ⟨fun he => of_decide_eq_true (hq ▸ decide_eq_true he),
     fun he => of_decide_eq_true (hq.symm ▸ decide_eq_true he)⟩⟩

def replaceLayer (r s t : Tier) : Tier := if t = r then s else t

def retargetKey (r s : Tier) : TierKey → TierKey
  | .mixed i => .mixed (replaceLayer r s i)
  | .outerPair i => .outerPair (replaceLayer r s i)
  | .single (.small (.outer i)) => .single (.small (.outer (replaceLayer r s i)))
  | .single (.large i) => .single (.large (replaceLayer r s i))
  | b => b

def outerArrival (large : Bool) (i : Tier) : LayerLetter :=
  if large then .large i else .small (.outer i)

private theorem layer_same (u : List TierKey) (r s : Tier) (h : sameCell u r s) (i : Tier) (hi : i ∈ liveLayers u) :
    replaceLayer r s i = i := by
  by_cases he : i = r
  · subst i
    obtain ⟨h₁,h₂⟩ := h r hi
    have he : s = r := le_antisymm (le_of_not_gt (fun hgt => (lt_irrefl r) (h₂.mpr hgt)))
      (le_of_not_gt (fun hlt => (lt_irrefl r) (h₁.mpr hlt)))
    simpa [replaceLayer] using he
  · exact if_neg he

private def cellRename (u : List TierKey) (r s : Tier) (h : sameCell u r s) : Renaming where
  support := {i | i = r ∨ i ∈ liveLayers u}
  apply := replaceLayer r s
  strict := by
    intro i hi j hj hij
    rcases hi with hi0 | hi' <;> rcases hj with hj0 | hj'
    · subst i; subst j; exact False.elim (lt_irrefl _ hij)
    · subst i
      rw [show replaceLayer r s r = s by simp [replaceLayer], layer_same u r s h j hj']
      exact (h j hj').1.mp hij
    · subst j
      rw [layer_same u r s h i hi',show replaceLayer r s r = s by simp [replaceLayer]]
      exact (h i hi').2.mp hij
    · rwa [layer_same u r s h i hi',layer_same u r s h j hj']

private theorem cell_rename_key (u : List TierKey) (r s : Tier) (h : sameCell u r s) (b : TierKey) :
    (cellRename u r s h).key b = retargetKey r s b := by
  cases b with
  | single a => cases a with
    | large _ => rfl
    | small a => cases a <;> rfl
  | _ => rfl

theorem retarget_fixed {u : List TierKey} {r s : Tier} (h : sameCell u r s) {b : TierKey} (hb : b ∈ u) :
    retargetKey r s b = b := by
  have hf {i : Tier} (hi : recordedLayer b = some i) : replaceLayer r s i = i :=
    layer_same u r s h i (List.mem_filterMap.mpr ⟨b,hb,hi⟩)
  cases b with
  | mixed i => exact congrArg TierKey.mixed (hf rfl)
  | outerPair i => exact congrArg TierKey.outerPair (hf rfl)
  | single a =>
    cases a with
    | large i => exact congrArg (fun x => TierKey.single (.large x)) (hf rfl)
    | small a => cases a with
      | inner _ => rfl
      | outer i => exact congrArg (fun x => TierKey.single (.small (.outer x))) (hf rfl)
  | _ => rfl

private theorem stock_supported (u : List TierKey) (r s : Tier) (h : sameCell u r s)
    (b : TierKey) (hb : b ∈ u) : (cellRename u r s h).keyOn b := by
  have hf {i : Tier} (hi : recordedLayer b = some i) : i ∈ (cellRename u r s h).support :=
    Or.inr (List.mem_filterMap.mpr ⟨b,hb,hi⟩)
  cases b with
  | mixed _ => exact hf rfl
  | outerPair _ => exact hf rfl
  | single b =>
    cases b with
    | large _ => exact hf rfl
    | small a => cases a with
      | inner _ => exact True.intro
      | outer _ => exact hf rfl
  | _ => exact True.intro

private theorem arrival_supported (u : List TierKey) (r s : Tier) (h : sameCell u r s) (large : Bool) :
    (cellRename u r s h).letterOn (outerArrival large r) := by
  cases large <;> exact Or.inl rfl

private theorem arrival_mapped (u : List TierKey) (r s : Tier) (h : sameCell u r s) (large : Bool) :
    (cellRename u r s h).letter (outerArrival large r) = outerArrival large s := by
  have he : replaceLayer r s r = s := by simp [replaceLayer]
  cases large
  · exact congrArg (fun i => LayerLetter.small (.outer i)) he
  · exact congrArg LayerLetter.large he

private theorem pick_fits_congr (u : List TierKey) (a b : LayerLetter)
    (h : ∀ x ∈ u, fits a x ↔ fits b x) : pick a u = pick b u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hh := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have he := h x (List.mem_cons_self ..)
    by_cases hs : fits a x
    · rw [pick, pick, if_pos hs, if_pos (he.mp hs), hh]
    · rw [pick, pick, if_neg hs, if_neg (fun h' => hs (he.mpr h')), hh]

private theorem fixed_map {u : List TierKey} {r s : Tier} (h : ∀ b ∈ u, retargetKey r s b = b) :
    u.map (retargetKey r s) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- In one weak-order cell the exact coded choice does not change. To
obtain the successor for another arrival in that cell, replace only the
chosen representative's layer in the output. No arbitrary greedy tie
or dropped transition is introduced. -/
theorem eval_same_cell (u : List TierKey) (large : Bool) (r s : Tier) (h : sameCell u r s) :
    eval (outerArrival large s) u = ((eval (outerArrival large r) u).1.map (retargetKey r s),
      (eval (outerArrival large r) u).2) := by
  let R := cellRename u r s h
  have hk (b : TierKey) : R.key b = retargetKey r s b := cell_rename_key u r s h b
  have hp := arrival_mapped u r s h large
  change R.letter (outerArrival large r) = outerArrival large s at hp
  have ho : R.letterOn (outerArrival large r) := arrival_supported u r s h large
  have hf (b : TierKey) (hb : b ∈ u) : fits (outerArrival large r) b ↔ fits (outerArrival large s) b := by
    have he := R.fits_map ho (stock_supported u r s h b hb)
    rw [hp,hk b,retarget_fixed h hb] at he
    exact he.symm
  have he := pick_fits_congr u (outerArrival large r) (outerArrival large s) hf
  have hx : R.key = retargetKey r s := funext hk
  have hm : u.map (retargetKey r s) = u := fixed_map (fun b hb => retarget_fixed h hb)
  unfold eval
  rw [← he]
  cases hs : pick (outerArrival large r) u with
  | none =>
    change (TierKey.single (outerArrival large s)::u,1) = ((TierKey.single (outerArrival large r)::u).map (retargetKey r s),1)
    rw [List.map_cons, hm, ← hk]
    change (TierKey.single (outerArrival large s)::u,1) = (.single (R.letter (outerArrival large r))::u,1)
    rw [hp]
  | some b =>
    -- The structural picker always returns an occurrence in the source.
    have hmem (v : List TierKey) (a : LayerLetter) (c : TierKey) (h : pick a v = some c) : c ∈ v := by
      induction v with
      | nil => simp [pick] at h
      | cons x v ih =>
        rw [pick] at h
        split at h
        · split at h
          · have e : x = c := Option.some.inj h
            subst c; exact List.mem_cons_self ..
          · rename_i d hd
            split at h
            · have e : d = c := Option.some.inj h
              subst c; exact List.mem_cons_of_mem _ (ih hd)
            · have e : x = c := Option.some.inj h
              subst c; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih h)
    have hb := hmem u (outerArrival large r) b hs
    have hh := R.after_map ho (stock_supported u r s h b hb)
    rw [hp, hk b, retarget_fixed h hb, hx] at hh
    change (u.erase b ++ (after b (outerArrival large s)).toList,0) =
      ((u.erase b ++ (after b (outerArrival large r)).toList).map (retargetKey r s),0)
    rw [List.map_append, fixed_map (fun b hb => retarget_fixed h (List.mem_of_mem_erase hb))]
    have hto (c : Option TierKey) : (c.map (retargetKey r s)).toList = c.toList.map (retargetKey r s) := by
      cases c <;> rfl
    have hopt := congrArg Option.toList hh
    rw [hto] at hopt
    exact congrArg (fun a => (u.erase b ++ a,0)) hopt.symm

end BFAsymptotic.ExactNode
