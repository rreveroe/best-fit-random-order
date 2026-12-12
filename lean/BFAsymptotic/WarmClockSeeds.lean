import BFAsymptotic.WarmLiveSlots

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmSlots WarmTag
open scoped Classical

variable {A : Type*}

/-- The seed's opening event, at its original clock and physical index. -/
def SeedOpen (I : Input A) (k : Clock I) (a : A) : Prop :=
  SmallAt I k a ∧ target (loads (I.frame k.val)) (I.size a) = none

private theorem target_of_land_existing (size : A → ℝ) (s : Table) (a : A) (j : ℕ)
    (hj : j < s.length) (hd : land size s (.regular a) = some j) :
    target (loads s) (size a) = some (idx s ⟨j,hj⟩) := by
  cases ht : target (loads s) (size a) with
  | none =>
    simp only [land,ht,Option.map_none,Option.getD_none,Option.some.injEq] at hd
    omega
  | some i =>
    simp only [land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hd
    exact congrArg some (Fin.ext hd)

private theorem target_none_of_land_new (size : A → ℝ) (s : Table) (a : A)
    (hd : land size s (.regular a) = some s.length) : target (loads s) (size a) = none := by
  cases ht : target (loads s) (size a) with
  | none => rfl
  | some i =>
    have hi : i.val < s.length := by simpa [loads] using i.isLt
    simp only [land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hd
    omega

private theorem legal_get_of_some {s : Table} (h : Legal s) {j : ℕ} {b : Box} (hb : s[j]? = some b) : Valid b := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hb
  change s.get ⟨j,hj⟩ = b at he
  exact he ▸ h ⟨j,hj⟩

/-- If the tick touched a new singleton and left just one regular S in
its history, this tick must have opened it. A legal fill cannot manufacture
such a record by modifying an existing box. -/
private theorem seed_after_touch (size : A → ℝ) (s : Table) (e : Action A) (j : ℕ) (z : Box)
    (hl : Legal s) (hact : e.Legal size s) (hd : land size s e = some j)
    (hz : (replay size s e)[j]? = some z) (hs : SingleSeed z) :
    ∃ a, e = .regular a ∧ size a ≤ 1/2 ∧ j = s.length ∧
      target (loads s) (size a) = none ∧ z.load = size a := by
  cases e with
  | regular a =>
    cases ht : target (loads s) (size a) with
    | none =>
      simp only [land,ht,Option.map_none,Option.getD_none,Option.some.injEq] at hd
      subst j
      have he : z = (⟨size a,false,[role (size a)]⟩ : Box) := by simpa [replay,ht,openBin,eq_comm] using hz
      have hr : role (size a) = S := by simpa [he,SingleSeed] using hs
      have hx : size a ≤ 1/2 := by
        unfold role at hr
        split at hr <;> simp_all
      exact ⟨a,rfl,hx,rfl,ht,by rw [he]⟩
    | some i =>
      simp only [land,ht,Option.map_some,Option.getD_some,Option.some.injEq] at hd
      subst j
      have hi : i.val < s.length := by simpa [loads] using i.isLt
      let b := s.get ⟨i.val,hi⟩
      have hb : s[i.val]? = some b := by simp [b,hi]
      have hd' : land size s (.regular a) = some i.val := by simp [land,ht]
      obtain ⟨y,hy,hput⟩ := regular_landing size s a i.val hd'
      have hzy : z = y := Option.some.inj (hz.symm.trans hy)
      have he : z = put b (role (size a)) (size a) := hzy.trans (hput _ hb)
      exact (legal_fill_not_seed b (legal_get_of_some hl hb) _ _ (he ▸ hs)).elim
  | extraOpen x =>
    change some s.length = some j at hd
    have hj := Option.some.inj hd
    subst j
    have he : z = (⟨x,false,[E]⟩ : Box) := by simpa [replay,openBin,eq_comm] using hz
    simp [he,SingleSeed] at hs
  | extraFill i x =>
    change some i = some j at hd
    have hj := Option.some.inj hd
    subst j
    obtain ⟨hi,_,_⟩ := hact
    let b := s.get ⟨i,hi⟩
    have hb : z = put b E x := by simpa [replay,dif_pos hi,fill,hi,b,eq_comm] using hz
    exact (legal_fill_not_seed b (hl ⟨i,hi⟩) E x (hb ▸ hs)).elim
  | skip => change none = some j at hd; contradiction

/-- The chronological opening of an unchanged new small singleton, and
absence of any intervening touch to that bin. -/
theorem seed_origin (I : Input A) (hl : I.Legal) (t j : ℕ) (ht : t ≤ I.n) (z : Box)
    (hz : (I.frame t)[j]? = some z) (hs : SingleSeed z) :
    ∃ k : Clock I, ∃ a, k.val < t ∧ SeedOpen I k a ∧ j = (I.frame k.val).length ∧
      z.load = I.size a ∧ (∀ u : ℕ, k.val < u → u < t → I.dest u ≠ some j) := by
  induction t with
  | zero =>
    have hz' : (beginWith I.initial)[j]? = some z := hz
    obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hz'
    have ho : z.log.old = true := by rw [← he]; simp [beginWith]
    exact ((Bool.false_ne_true) (hs.1.symm.trans ho)).elim
  | succ t ih =>
    have hk : t < I.n := by omega
    by_cases hh : I.dest t = some j
    · obtain ⟨a,ha,hx,hj,hopen,hload⟩ := seed_after_touch I.size (I.frame t) (I.action t) j z
        (I.frame_legal hl t hk.le) (hl.2 t hk) hh hz hs
      refine ⟨⟨t,hk⟩,a,Nat.lt_succ_self _,⟨⟨ha,hx⟩,hopen⟩,hj,hload,fun u h₁ h₂ => ?_⟩
      change t < u at h₁
      omega
    · have he := replay_untouched I.size (I.frame t) (I.action t) j hh
      have hprev : (I.frame t)[j]? = some z := he.symm.trans hz
      obtain ⟨k,a,hk',ho,hj,hx,hu⟩ := ih hk.le hprev
      refine ⟨k,a,by omega,ho,hj,hx,fun u hku hu' => ?_⟩
      by_cases heq : u = t
      · subst u; exact hh
      · exact hu u hku (by omega)

/-- A born SS cannot be created on or after the opening of a different
still-waiting small singleton. This is the chronological fact needed for
the skip branch, not a monotonicity statement about BF's total cost. -/
theorem pair_before_pending_seed (I : Input A) (hl : I.Legal)
    {s t b : Clock I} {a : A} {j : ℕ} {z : Box}
    (_hst : s < t) (hs : SeedOpen I s a) (hj : j = (I.frame s.val).length)
    (hz : (I.frame t.val)[j]? = some z) (hseed : SingleSeed z)
    (hquiet : ∀ u : ℕ, s.val < u → u < t.val → I.dest u ≠ some j)
    (hbt : b < t) (hp : PairBirth I b) : b < s := by
  by_contra! hsb
  obtain ⟨a',d,p,hsmall,hbd,hp₀,hp₁⟩ := hp
  have hdlen := (List.getElem?_eq_some_iff.mp hp₀).choose
  have hdest : I.dest s = some j := by simp [Input.dest,hs.1.1,land,hs.2,hj]
  by_cases he : b = s
  · subst b
    have hdx : d = j := Option.some.inj (hbd.symm.trans hdest)
    omega
  · have hsb' : s < b := lt_of_le_of_ne hsb (Ne.symm he)
    have hhold : (I.frame b.val)[j]? = some z := by
      have heq := I.untouched b.val t.val j hbt.le (fun u hu₁ hu₂ => hquiet u (lt_of_lt_of_le hsb' hu₁) hu₂)
      exact heq.symm.trans hz
    obtain ⟨hjlen,hjget⟩ := List.getElem?_eq_some_iff.mp hhold
    obtain ⟨hdlen',hdget⟩ := List.getElem?_eq_some_iff.mp hp₀
    obtain ⟨_,_,htape⟩ := I.prefix_segment hl b.val b.isLt.le
    have hjs : SingleSeed ((I.frame b.val).get ⟨j,hjlen⟩) := by
      change SingleSeed ((I.frame b.val)[j]); rw [hjget]; exact hseed
    have hds : SingleSeed ((I.frame b.val).get ⟨d,hdlen'⟩) := by
      change SingleSeed ((I.frame b.val)[d]); rw [hdget]; exact hp₁
    have hsame := single_seed_unique I.initial hl.1 htape ⟨j,hjlen⟩ ⟨d,hdlen'⟩ hjs hds
    have hdx : j = d := congrArg Fin.val hsame
    apply hquiet b.val hsb' hbt
    rw [hdx]
    exact hbd

/-- Older live slots can be tested at the seed's true birth; those born
later are bare L bins, so cannot be bypassed by a compatible S seed. -/
theorem physical_skip_pair (I : Input A) (hl : I.Legal) {t : Clock I} {a : A}
    (ha : SmallAt I t a) (hp : PairBirth I t) :
    PhysicalService I.roomAtBirth (poolBefore I t.val) (I.labelRequest t a) none := by
  obtain ⟨a',j,z,ha',hd,hz,hs⟩ := hp
  have he := Action.regular.inj (ha.1.symm.trans ha'.1)
  subst a'
  obtain ⟨s,x,hst,hopen,hj,hx,hquiet⟩ := seed_origin I hl t.val j t.isLt.le z hz hs
  obtain ⟨hjlen,hjget⟩ := List.getElem?_eq_some_iff.mp hz
  let k := idx (I.frame t.val) ⟨j,hjlen⟩
  let v := physicalView I t a
  have hd' : land I.size (I.frame t.val) (.regular a) = some j := by simpa only [Input.dest,ha.1] using hd
  have htarg : target (loads (I.frame t.val)) (I.size a) = some k := target_of_land_existing _ _ _ _ hjlen hd'
  have hload : (loads (I.frame t.val)).get k = I.size x := by
    rw [show k = idx _ ⟨j,hjlen⟩ from rfl,get_loads,show (I.frame t.val).get ⟨j,hjlen⟩ = z from hjget,hx]
  refine .seed (loads (I.frame s.val)) _ v (I.size x) k hopen.1.2 hopen.2 hload htarg ?_
  intro b hb hf
  have hbt : b.val < t.val := hf.1
  obtain ⟨q,hqb,hqt⟩ := live_record hb hbt t.isLt.le
  have htload : (loads (I.frame t.val)).get (v.bin b hb hf.1) = q.load := by
    obtain ⟨_,hq⟩ := List.getElem?_eq_some_iff.mp hqt
    change (loads (I.frame t.val)).get (idx _ _) = q.load
    rw [get_loads]
    exact congrArg Box.load hq
  by_cases hbs : b < s
  · left
    have hb' : b ∈ poolBefore I s.val := by
      obtain ⟨hbr,hprev⟩ := (mem_poolBefore t.val b).mp hb
      exact (mem_poolBefore s.val b).mpr ⟨hbr,fun u hu => hprev u (hu.trans hst)⟩
    obtain ⟨q',hqb',hqs⟩ := live_record hb' hbs (Nat.le_trans hst.le t.isLt.le)
    have heq : q' = q := Option.some.inj (hqb'.symm.trans hqb)
    obtain ⟨hj',hq'⟩ := List.getElem?_eq_some_iff.mp hqs
    refine ⟨idx _ ⟨(I.dest b).getD 0,hj'⟩,?_⟩
    rw [htload,get_loads,show (I.frame s.val).get ⟨_,hj'⟩ = q' from hq',heq]
  · right
    have hlarge : LargeBirth I b := by
      rcases ((mem_poolBefore t.val b).mp hb).1.1 with h | h
      · exact h
      · exact (hbs (pair_before_pending_seed I hl hst hopen hj hz hs hquiet hbt h)).elim
    obtain ⟨y,hy,hybig,hybin⟩ := hlarge
    have hy' : land I.size (I.frame b.val) (.regular y) = some (I.frame b.val).length := by
      simpa only [Input.dest,hy] using hybin
    have hyt := target_none_of_land_new _ _ _ hy'
    have hz' : (⟨I.size y,false,[role (I.size y)]⟩ : Box) = q := by
      simpa [Input.frame,hy,replay,hyt,openBin,hybin] using hqb
    rw [htload,← hz']
    exact hybig

theorem physical_skip_open {I : Input A} {t : Clock I} {a : A} (h : SeedOpen I t a) :
    PhysicalService I.roomAtBirth (poolBefore I t.val) (I.labelRequest t a) none :=
  .opening _ (physicalView I t a) h.2

end BFAsymptotic.WarmClock
