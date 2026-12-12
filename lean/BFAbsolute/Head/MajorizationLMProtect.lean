import BFAbsolute.Head.FullRows
import BFAbsolute.Cut.Receipts
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section

/-- The physical dust labels at third price. -/
def lmDustLabels (I : Instance) : Finset (Label I) :=
  Finset.univ.filter fun i => I.size i ≤ 1 / 3

/-- The physical large labels at third price. -/
def lmLargeLabels (I : Instance) : Finset (Label I) :=
  Finset.univ.filter fun i => 1 / 2 < I.size i

/-- The six optimal LM pairs cover the entire input. Their six media use
strictly more than two units of the residual volume left by the larges. -/
theorem full_third_six_dust_budget (I : Instance) (hk : opt I = 6)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ)) :
    (lmLargeLabels I).card = 6 ∧
      (∑ i ∈ lmDustLabels I, I.size i) < (∑ i ∈ lmLargeLabels I, (1 - I.size i)) - 2 ∧
      ∀ i ∈ lmDustLabels I, I.size i < 1 / 6 := by
  obtain ⟨pack, hp⟩ := (opt_spec I).2.1
  let S (j : Fin (opt I)) := Finset.univ.filter fun i : Label I => pack i = j
  have hrows (j : Fin (opt I)) := full_third_row (S j) I.size (fun i _ => I.size_pos i)
    (hp j) (full_third_opt_units I pack hp hfull j)
  choose l hls m hms hne hL _hLu hM hMu hsmall using hrows
  let R (j : Fin (opt I)) := ((S j).erase (l j)).erase (m j)
  have hlj (j : Fin (opt I)) : pack (l j) = j := (Finset.mem_filter.mp (hls j)).2
  have hrest (j : Fin (opt I)) (i : Label I) (hi : i ∈ R j) : I.size i < 1 / 6 := by
    exact (Finset.single_le_sum (fun a _ => (I.size_pos a).le) hi).trans_lt (hsmall j)
  have hR (j : Fin (opt I)) : (lmDustLabels I).filter (fun i => pack i = j) = R j := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiD, hiP⟩ := Finset.mem_filter.mp hi
      have hd : I.size i ≤ 1 / 3 := (Finset.mem_filter.mp hiD).2
      have hil : i ≠ l j := fun h => by rw [h] at hd; linarith only [hd, hL j]
      have him : i ≠ m j := fun h => by rw [h] at hd; exact (not_le_of_gt (hM j)) hd
      exact Finset.mem_erase.mpr ⟨him, Finset.mem_erase.mpr ⟨hil, by simp [S, hiP]⟩⟩
    · intro hi
      have hs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hd : I.size i ≤ 1 / 3 := by linarith only [hrest j i hi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
        (Finset.mem_filter.mp hs).2⟩
  have hLarge : lmLargeLabels I = Finset.univ.image l := by
    ext i
    constructor
    · intro hi
      have hbig := (Finset.mem_filter.mp hi).2
      refine Finset.mem_image.mpr ⟨pack i, Finset.mem_univ _, ?_⟩
      by_contra h
      have hm : i ≠ m (pack i) := fun he => by rw [he] at hbig; exact (not_le_of_gt hbig) (hMu _)
      have hr : i ∈ R (pack i) := Finset.mem_erase.mpr
        ⟨hm, Finset.mem_erase.mpr ⟨fun he => h he.symm, by simp [S]⟩⟩
      linarith only [hbig, hrest (pack i) i hr]
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL j⟩
  have hlinj : Function.Injective l := fun a b h => (hlj a).symm.trans ((congrArg pack h).trans (hlj b))
  refine ⟨by rw [hLarge, Finset.card_image_of_injective _ hlinj]; simp [hk], ?_, ?_⟩
  · have hrow (j : Fin (opt I)) : (∑ i ∈ R j, I.size i) < (1 - I.size (l j)) - 1 / 3 := by
      have hm : m j ∈ (S j).erase (l j) := Finset.mem_erase.mpr ⟨(hne j).symm, hms j⟩
      have hs₁ := Finset.sum_erase_add (S j) I.size (hls j)
      have hs₂ := Finset.sum_erase_add ((S j).erase (l j)) I.size hm
      change (∑ i ∈ R j, I.size i) + I.size (m j) = _ at hs₂
      have hv : (∑ i ∈ S j, I.size i) ≤ 1 := hp j
      linarith only [hs₁, hs₂, hv, hM j]
    have hout := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (hrow j).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, hrow _⟩
    rw [Finset.sum_sub_distrib] at hout
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk] at hout
    have hD : (∑ i ∈ lmDustLabels I, I.size i) = ∑ j, ∑ i ∈ R j, I.size i := by
      rw [← Finset.sum_fiberwise (lmDustLabels I) pack I.size]
      exact Finset.sum_congr rfl (fun j _ => by rw [hR])
    rw [hD, hLarge, Finset.sum_image hlinj.injOn]
    linarith only [hout]
  · intro i hi
    exact hrest (pack i) i (by rw [← hR]; exact Finset.mem_filter.mpr ⟨hi, rfl⟩)

/-- In the full-price six-bin setting, three distinct previously arrived
large-only bins cannot simultaneously refuse one dust-size increment. The
hypothesis `honly` says that every other receipt in each bin is dust. -/
theorem full_third_six_three_large_fit (I : Instance) (π : Order I) (hk : opt I = 6)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    (t : ℕ) (ht : t ≤ I.n) (large : Fin 3 → Fin I.n)
    (hbefore : ∀ j, (large j).val < t) (hlarge : ∀ j, 1 / 2 < I.size (π (large j)))
    (hdist : Function.Injective (fun j => destAt I π (large j)))
    (honly : ∀ j i, i ∈ receipts I π (destAt I π (large j)) t → i ≠ large j → I.size (π i) ≤ 1 / 3)
    {x : ℝ} (hx : x < 1 / 6) :
    ∃ j, load (stateAfter I π t) (destAt I π (large j)) + x ≤ 1 := by
  classical
  obtain ⟨hLcard, hbudget, _⟩ := full_third_six_dust_budget I hk hfull
  let R (j : Fin 3) := (receipts I π (destAt I π (large j)) t).erase (large j)
  let D := (lmDustLabels I).map π.symm.toEmbedding
  have hD : (∑ i ∈ D, I.size (π i)) = ∑ i ∈ lmDustLabels I, I.size i := by
    simp [D]
  have hsub : Finset.univ.biUnion R ⊆ D := by
    intro i hi
    obtain ⟨j, _, hji⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hne, hiR⟩ := Finset.mem_erase.mp hji
    have hd := honly j i hiR hne
    exact Finset.mem_map.mpr ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
      π.symm_apply_apply _⟩
  have hdis : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      j ≠ k → Disjoint (R j) (R k) := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro i hj hi
    have ha := (mem_receipts.mp (Finset.mem_of_mem_erase hj)).2
    have hb := (mem_receipts.mp (Finset.mem_of_mem_erase hi)).2
    exact hne (hdist (ha.trans hb.symm))
  have hused := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => I.size (π i)) hsub
    (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_biUnion (fun j hj k hk hne => hdis j hj k hk hne), hD] at hused
  let L : Finset (Label I) := Finset.univ.image fun j => π (large j)
  have hLin : Function.Injective (fun j => π (large j)) := fun a b h =>
    hdist (congrArg (destAt I π) (π.injective h))
  have hLsub : L ⊆ lmLargeLabels I := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlarge j⟩
  have hL3 : L.card = 3 := by
    rw [show L = _ by rfl, Finset.card_image_of_injective _ hLin]
    simp
  let C := lmLargeLabels I \ L
  have hC3 : C.card = 3 := by
    rw [show C = _ by rfl, Finset.card_sdiff_of_subset hLsub, hLcard, hL3]
  have hCs : (∑ i ∈ C, (1 - I.size i)) < 3 / 2 := by
    have hpt (i : Label I) (hi : i ∈ C) : 1 - I.size i < 1 / 2 := by
      have hiL := (Finset.mem_sdiff.mp hi).1
      linarith only [(Finset.mem_filter.mp hiL).2]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    have h := Finset.sum_lt_sum (fun i hi => (hpt i hi).le) ⟨i, hi, hpt i hi⟩
    simpa [hC3, nsmul_eq_mul] using h
  have hLs : (∑ i ∈ L, (1 - I.size i)) = ∑ j : Fin 3, (1 - I.size (π (large j))) :=
    Finset.sum_image hLin.injOn
  have htotal := Finset.sum_sdiff (f := fun i => 1 - I.size i) hLsub
  change (∑ i ∈ C, (1 - I.size i)) + (∑ i ∈ L, (1 - I.size i)) = _ at htotal
  rw [hLs] at htotal
  by_contra! hfail
  have hpt (j : Fin 3) : (1 - I.size (π (large j))) - x < ∑ i ∈ R j, I.size (π i) := by
    have hm : large j ∈ receipts I π (destAt I π (large j)) t := mem_receipts.mpr ⟨hbefore j, rfl⟩
    have hsum := Finset.sum_erase_add _ (fun i => I.size (π i)) hm
    rw [← load_eq_sum_receipts I π _ t ht] at hsum
    have hh := hfail j
    change (∑ i ∈ R j, I.size (π i)) + I.size (π (large j)) = _ at hsum
    linarith only [hsum, hh]
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (hpt j).le)
    ⟨(0 : Fin 3), Finset.mem_univ _, hpt 0⟩
  rw [Finset.sum_sub_distrib] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [← htotal] at hbudget
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hh
  linarith only [hbudget, hused, hCs, hx, hh]

/-- The physical arriving-dust form of three-large refusal. Unlike the
numeric lemma, this needs only the ordinary third-price dust predicate. -/
theorem full_third_six_three_large_fit_arrival (I : Instance) (π : Order I)
    (hk : opt I = 6) (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    (i : Fin I.n) (hdust : I.size (π i) ≤ 1 / 3) (large : Fin 3 → Fin I.n)
    (hbefore : ∀ j, large j < i) (hlarge : ∀ j, 1 / 2 < I.size (π (large j)))
    (hdist : Function.Injective (fun j => destAt I π (large j)))
    (honly : ∀ j k, destAt I π k = destAt I π (large j) → k ≠ large j → I.size (π k) ≤ 1 / 3) :
    ∃ j, load (stateAfter I π i.val) (destAt I π (large j)) + I.size (π i) ≤ 1 :=
  full_third_six_three_large_fit I π hk hfull i.val i.isLt.le large hbefore hlarge hdist
    (fun j k hk hne => honly j k (mem_receipts.mp hk).2.symm hne)
    ((full_third_six_dust_budget I hk hfull).2.2 _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdust⟩))

/-- If large `0` opens its bin after three no-smaller larges, at every later
time one of those four bins is clean and has the size of large `0`. Equal
large sizes are allowed; the clean witness need not be the bin of large `0`. -/
theorem full_third_six_same_size_protected (I : Instance) (π : Order I)
    (hk : opt I = 6) (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    (large : Fin 4 → Fin I.n) (hlarge : ∀ j, 1 / 2 < I.size (π (large j)))
    (hdist : Function.Injective (fun j => destAt I π (large j)))
    (hprev : ∀ j ≠ 0, large j < large 0)
    (hsize : ∀ j, I.size (π (large 0)) ≤ I.size (π (large j)))
    (hopen : target (stateAfter I π (large 0).val) (I.size (π (large 0))) = none)
    (honly : ∀ j i, destAt I π i = destAt I π (large j) → i ≠ large j → I.size (π i) ≤ 1 / 3)
    (t : ℕ) (hstart : (large 0).val + 1 ≤ t) (ht : t ≤ I.n) :
    ∃ j, I.size (π (large j)) = I.size (π (large 0)) ∧
      load (stateAfter I π t) (destAt I π (large j)) = I.size (π (large 0)) := by
  let B (j : Fin 4) := destAt I π (large j)
  let W (j : Fin 4) := I.size (π (large j))
  change ∃ j, W j = W 0 ∧ load (stateAfter I π t) (B j) = W 0
  have hlater (j : Fin 4) : (large j).val ≤ (large 0).val := by
    by_cases hj : j = 0
    · simp [hj]
    · exact (hprev j hj).le
  revert ht
  refine Nat.le_induction ?_ ?_ t hstart
  · intro _
    refine ⟨0, rfl, ?_⟩
    have hb : B 0 = (stateAfter I π (large 0).val).length := by
      simp [B, destAt, hopen]
    rw [load_succ, if_pos rfl, load_eq_zero_of_ge _ hb.ge, zero_add]
  · intro k hk₀ ih hk₁
    obtain ⟨j, hjW, hjB⟩ := ih (by omega)
    let i : Fin I.n := ⟨k, by omega⟩
    have hall (a : Fin 4) : large a < i := by
      have h := hlater a
      change (large a).val < k
      omega
    by_cases hd : destAt I π i = B j
    · by_cases hex : ∃ a, a ≠ j ∧ W a = W 0 ∧ load (stateAfter I π k) (B a) = W 0
      · obtain ⟨a, haj, haW, haB⟩ := hex
        refine ⟨a, haW, ?_⟩
        have hne : B a ≠ destAt I π i := fun h => haj (hdist (h.trans hd))
        rw [show k = i.val from rfl, load_succ, if_neg hne, add_zero]
        exact haB
      exfalso
      let s := stateAfter I π k
      have hwind (a : Fin 4) : B a < s.length :=
        (destAt_lt I π (large a)).trans_le (length_mono_between I π
          (Nat.succ_le_of_lt (hall a)) (by omega))
      have hload (a : Fin 4) : W a ≤ load s (B a) := by
        rw [show s = stateAfter I π k from rfl, load_eq_sum_receipts I π _ _ (by omega)]
        exact Finset.single_le_sum (fun b _ => (I.size_pos (π b)).le)
          (mem_receipts.mpr ⟨hall a, rfl⟩)
      have hgt (a : Fin 4) (haj : a ≠ j) : W 0 < load s (B a) := by
        by_contra! hn
        have hle : W 0 ≤ W a := hsize a
        have he := le_antisymm hn (hle.trans (hload a))
        exact hex ⟨a, haj, le_antisymm ((hload a).trans_eq he) hle, he⟩
      have hdi : I.size (π i) ≤ 1 / 3 := honly j i hd (ne_of_gt (hall j))
      obtain ⟨a, ha⟩ := full_third_six_three_large_fit_arrival I π hk hfull i hdi
        (fun a : Fin 3 => large (j.succAbove a)) (fun a => hall (j.succAbove a))
        (fun a => hlarge (j.succAbove a)) (hdist.comp Fin.succAbove_right_injective)
        (fun a => honly (j.succAbove a))
      let acc : Fin s.length := ⟨B (j.succAbove a), hwind _⟩
      have ha' : s.get acc + I.size (π i) ≤ 1 := by
        rw [← load_eq_get]
        exact ha
      have hd' : ((target s (I.size (π i))).map Fin.val).getD s.length = B j := hd
      cases hb : target s (I.size (π i)) with
      | none =>
        simp only [hb, Option.map_none, Option.getD_none] at hd'
        exact (Nat.ne_of_lt (hwind j)) hd'.symm
      | some b =>
        simp only [hb, Option.map_some, Option.getD_some] at hd'
        have hmax := ((target_eq_some_iff s (I.size (π i)) b).mp hb).2.1 acc ha'
        rw [← load_eq_get s acc, ← load_eq_get s b, hd', hjB] at hmax
        exact (not_lt_of_ge hmax) (hgt (j.succAbove a) (Fin.succAbove_ne j a))
    · refine ⟨j, hjW, ?_⟩
      rw [show k = i.val from rfl, load_succ, if_neg (fun h => hd h.symm), add_zero]
      exact hjB

end

end BFAbsolute.Head
