import BFAbsolute.Head.DosaSgallStructure

/-! Actual predecessor and subset-volume bounds, Dósa–Sgall Lemma 4.4(iv)–(v). -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

/-- Opening pair of any regular or big bin. The exceptional opener is
allowed using just its actual shared offline capacity with the designated
small singleton. This deliberately does not assume a second refusal for
a huge opener when the predecessor is not common. -/
structure D44OpeningPair (I : Instance) (π : Order I) (b : Fin (bins I π))
    (c d : Fin I.n) : Prop where
  pair : AdjacentOpeningPair I π b c d
  opener : I.size (π c) ≤ 1 / 2 ∨
    ∃ D j, SmallSingleton I π D j ∧ I.size (π j) + I.size (π c) ≤ 1

private theorem d44_mono_final (b : Fin (bins I π)) {j : Fin I.n} :
    load (stateAfter I π j.val) b.val ≤ bfLoad I π b := by
  rw [bfLoad, load_eq_sum_receipts I π b.val _ j.isLt.le, load_eq_sum_receipts I π b.val _ le_rfl]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_receipts.mpr ⟨i.isLt, (mem_receipts.mp hi).2⟩)
    (fun i _ _ => (I.size_pos (π i)).le)

private theorem d44_refuses_final {a : Fin (bins I π)} {j : Fin I.n} (hr : RefusesAt I π a j) :
    1 < bfLoad I π a + I.size (π j) :=
  hr.trans_le (add_le_add_right (d44_mono_final a) _)

private theorem d44_pair_size {b : Fin (bins I π)} {c d : Fin I.n}
    (hp : AdjacentOpeningPair I π b c d) : I.size (π c) + I.size (π d) ≤ bfLoad I π b := by
  have hcd : c ≠ d := by intro he; have ha := hp.adjacent; rw [he] at ha; omega
  have hsub : ({c, d} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨mem_receipts.mpr ⟨c.isLt, (congrArg Fin.val hp.first_dest).symm⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr (mem_receipts.mpr ⟨d.isLt, (congrArg Fin.val hp.second_dest).symm⟩)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub
    (fun j _ _ => (I.size_pos (π j)).le)
  rwa [Finset.sum_pair hcd, ← load_eq_sum_receipts I π b.val I.n le_rfl] at hs

private theorem d44_old {a b : Fin (bins I π)} {c d : Fin I.n}
    (hp : AdjacentOpeningPair I π b c d) (hab : a < b) : IsOpenAt I π a c := by
  unfold IsOpenAt
  rw [← hp.opens]
  exact hab

private theorem d44_open_refuses {a b : Fin (bins I π)} {c d : Fin I.n}
    (hp : AdjacentOpeningPair I π b c d) (hab : a < b) : RefusesAt I π a c := by
  have hOld := d44_old hp hab
  have hn : a.val ≠ destAt I π c := by
    have he : destAt I π c = b.val := congrArg Fin.val hp.first_dest
    rw [he]
    exact (show a.val < b.val from hab).ne
  have hp0 : preLoad I π c ≤ 1 / 2 := by
    have he : destAt I π c = b.val := congrArg Fin.val hp.first_dest
    unfold preLoad
    rw [he, load_eq_zero_of_ge _ hp.opens.ge]
    norm_num
  simpa only [RefusesAt, ← load_eq_get] using
    low_destination_rejected_elsewhere I π c hp0 ⟨a.val, hOld⟩ hn

private theorem d44_singleton_before {a : Fin (bins I π)} {j c : Fin I.n}
    (hs : SmallSingleton I π a j) (ha : IsOpenAt I π a c) : j < c := by
  by_contra! h
  have hEmpty : receipts I π a.val c.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hk := mem_receipts.mp hi
    have he : i ∈ receipts I π a.val I.n := mem_receipts.mpr ⟨i.isLt, hk.2⟩
    rw [hs.1, Finset.mem_singleton] at he
    exact (not_lt_of_ge h) (by simpa only [he] using hk.1)
  have hpos := load_pos_of_lt I π c.val a.val ha
  rw [load_eq_sum_receipts I π a.val c.val c.isLt.le, hEmpty, Finset.sum_empty] at hpos
  exact (lt_irrefl _) hpos

/-- The common geometric core of both bounds in 4.4(iv). For the exceptional
huge opener, a fitting second item triggers the actual post-completion
witness from 4.3(i), even if the predecessor is not a common bin. Its sum
bound and separation from the small singleton give the same inequality as
two direct refusals. -/
theorem d44_ordered_pair_bound (hn : NoFitsAfterLast I π) {a b : Fin (bins I π)} {c d : Fin I.n}
    (h : D44OpeningPair I π b c d) (hab : a < b) : 2 < 2 * bfLoad I π a + bfLoad I π b := by
  have ha := d44_old h.pair hab
  have hsize := d44_pair_size h.pair
  have hfirst := d44_refuses_final (d44_open_refuses h.pair hab)
  have hboth (hr : RefusesAt I π a d) : 2 < 2 * bfLoad I π a + bfLoad I π b :=
    by linarith [d44_refuses_final hr]
  rcases h.opener with hnormal | ⟨D, j, hD, hcap⟩
  · exact hboth (opening_pair_refuses_of_nonhuge h.pair ha hnormal).2
  by_cases hr : RefusesAt I π a d
  · exact hboth hr
  · have hfit : load (stateAfter I π d.val) a.val + I.size (π d) ≤ 1 := le_of_not_gt hr
    obtain ⟨g₀, hg, hgDest, _, _, hsum⟩ := freaky_witness hn hab.ne.symm h.pair.first_dest
      h.pair.second_dest h.pair.opens h.pair.adjacent ha hcap hfit
    have hne : a ≠ D := by
      intro he
      subst D
      have hgMem : g₀ ∈ receipts I π a.val I.n :=
        mem_receipts.mpr ⟨g₀.isLt, (congrArg Fin.val hgDest).symm⟩
      rw [hD.1, Finset.mem_singleton] at hgMem
      have hj := d44_singleton_before hD ha
      have hc : c < d := by have hh := h.pair.adjacent; change c.val < d.val; omega
      exact (not_lt_of_ge ((hc.trans hg).le)) (hgMem ▸ hj)
    have ha' := other_bfLoad_of_singleton I π D a j hD.1 hne
    linarith

/-- Lemma 4.4(iv): for a light classified regular bin, the before bound
holds for every actual preceding bin, and the after bound holds for every
later classified regular or big bin. -/
theorem d44_light_before (hn : NoFitsAfterLast I π) {a b : Fin (bins I π)} {c d : Fin I.n}
    (h : D44OpeningPair I π b c d) (hab : a < b) {x : ℝ}
    (hload : bfLoad I π b = 2 / 3 - 2 * x) : 2 / 3 + x < bfLoad I π a :=
  by linarith [d44_ordered_pair_bound hn h hab]

theorem d44_light_after (hn : NoFitsAfterLast I π) {a b : Fin (bins I π)} {c d : Fin I.n}
    (h : D44OpeningPair I π b c d) (hab : a < b) {x : ℝ}
    (hload : bfLoad I π a = 2 / 3 - 2 * x) : 2 / 3 + 4 * x < bfLoad I π b :=
  by linarith [d44_ordered_pair_bound hn h hab]

/-- The exact class facts needed for Lemma 4.4(v), without selecting or
counting these classes. With a freaky bin, all other common openers are
nonhuge; the freaky bin has its own actual adjacent opening pair. -/
structure D44Classes (I : Instance) (π : Order I)
    (common big : Finset (Fin (bins I π))) (freaky : Option (Fin (bins I π))) : Prop where
  common_load : ∀ b ∈ common, bfLoad I π b < 5 / 6
  big_load : ∀ b ∈ big, 5 / 6 ≤ bfLoad I π b
  regular : ∀ b ∈ common, freaky ≠ some b → ∃ c d, D44OpeningPair I π b c d ∧
    (freaky.isSome → I.size (π c) ≤ 1 / 2)
  freaky_opening : ∀ b, freaky = some b → ∃ c d, AdjacentOpeningPair I π b c d ∧ 1 / 2 < I.size (π c)

private theorem d44_pair_before_opener {b F : Fin (bins I π)} {c d f₁ f₂ : Fin I.n}
    (hb : AdjacentOpeningPair I π b c d) (hF : AdjacentOpeningPair I π F f₁ f₂) (hbF : b < F) : d < f₁ := by
  have h1 : c < f₁ := by
    by_contra! h
    have hm := length_mono_between I π h c.isLt.le
    rw [← hb.opens, ← hF.opens] at hm
    exact (not_le_of_gt hbF) hm
  have h2 : d ≠ f₁ := fun e => hbF.ne (hb.second_dest.symm.trans (e ▸ hF.first_dest))
  have ha := hb.adjacent
  change d.val < f₁.val
  have hn : d.val ≠ f₁.val := fun he => h2 (Fin.ext he)
  omega

/-- Any ordered triple of actual common bins has total load strictly above
two. If the latest is regular, add two ordered-pair bounds; if it is freaky,
use the actual two-predecessor theorem 4.3(ii). -/
theorem d44_three_common_ordered (hn : NoFitsAfterLast I π)
    {common big : Finset (Fin (bins I π))} {freaky : Option (Fin (bins I π))}
    (h : D44Classes I π common big freaky) {a b c : Fin (bins I π)}
    (ha : a ∈ common) (hb : b ∈ common) (hc : c ∈ common) (hab : a < b) (hbc : b < c) :
    2 < bfLoad I π a + bfLoad I π b + bfLoad I π c := by
  by_cases hf : freaky = some c
  · obtain ⟨f₁, f₂, hF, hhuge⟩ := h.freaky_opening c hf
    have hnf : freaky ≠ some b := fun he => hbc.ne (Option.some.inj (he.symm.trans hf))
    obtain ⟨u, v, hB, hsmall⟩ := h.regular b hb hnf
    have hs := hsmall (by simp [hf])
    exact (freaky_two_predecessors hn hB.pair hF (d44_old hB.pair hab)
      (d44_pair_before_opener hB.pair hF hbc) (h.common_load a ha) (h.common_load b hb)
      (h.common_load c hc) hs hhuge).2
  · obtain ⟨u, v, hp, _⟩ := h.regular c hc hf
    linarith [d44_ordered_pair_bound hn hp (hab.trans hbc), d44_ordered_pair_bound hn hp hbc]

private theorem d44_three_subset (hn : NoFitsAfterLast I π)
    {common big : Finset (Fin (bins I π))} {freaky : Option (Fin (bins I π))}
    (h : D44Classes I π common big freaky)
    (S : Finset (Fin (bins I π))) (hS : S ⊆ common) (hc : S.card = 3) :
    2 < ∑ b ∈ S, bfLoad I π b := by
  classical
  have hne := Finset.card_pos.mp (by omega : 0 < S.card)
  let z := S.max' hne
  have hz : z ∈ S := Finset.max'_mem S hne
  have hp : (S.erase z).card = 2 := by have he := Finset.card_erase_add_one hz; omega
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hp
  have hu : u ∈ S.erase z := by simp [heq]
  have hv : v ∈ S.erase z := by simp [heq]
  have hut : u < z := lt_of_le_of_ne (Finset.le_max' S u (Finset.mem_of_mem_erase hu)) (Finset.mem_erase.mp hu).1
  have hvt : v < z := lt_of_le_of_ne (Finset.le_max' S v (Finset.mem_of_mem_erase hv)) (Finset.mem_erase.mp hv).1
  have hs := Finset.sum_erase_add S (bfLoad I π) hz
  rw [heq, Finset.sum_pair huv] at hs
  rcases lt_or_gt_of_ne huv with hh | hh
  · linarith [d44_three_common_ordered hn h (hS (Finset.mem_of_mem_erase hu))
      (hS (Finset.mem_of_mem_erase hv)) (hS hz) hh hvt]
  · linarith [d44_three_common_ordered hn h (hS (Finset.mem_of_mem_erase hv))
      (hS (Finset.mem_of_mem_erase hu)) (hS hz) hh hut]

private theorem d44_common_average (hn : NoFitsAfterLast I π)
    {common big : Finset (Fin (bins I π))} {freaky : Option (Fin (bins I π))}
    (h : D44Classes I π common big freaky)
    (S : Finset (Fin (bins I π))) (hS : S ⊆ common) (hc : 3 ≤ S.card) :
    (2 / 3 : ℝ) * S.card < ∑ b ∈ S, bfLoad I π b := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.card = 3
    · rw [he]; norm_num; exact d44_three_subset hn h S hS he
    · have hne := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S (bfLoad I π) hne
      have hcard := Finset.card_erase_add_one hb
      have hcardR : ((S.erase b).card : ℝ) + 1 = S.card := by exact_mod_cast hcard
      have hr := ih (S.erase b) (Finset.erase_ssubset hb) ((Finset.erase_subset b S).trans hS) (by omega)
      have hbig : 2 / 3 < bfLoad I π b := by
        by_contra! hlo
        have hs := Finset.sum_le_sum (s := S.erase b) (fun i hi =>
          (hmax i (Finset.mem_of_mem_erase hi)).trans hlo)
        simp only [Finset.sum_const, nsmul_eq_mul] at hs
        linarith
      linarith [Finset.sum_erase_add S (bfLoad I π) hb]

/-- Lemma 4.4(v): every subset of actual common and big bins containing at
least three common bins has total load strictly larger than two thirds of
its cardinality. The subset may contain the freaky bin, with no restriction
on its position. -/
theorem d44_common_big_subset_volume (hn : NoFitsAfterLast I π)
    {common big : Finset (Fin (bins I π))} {freaky : Option (Fin (bins I π))}
    (h : D44Classes I π common big freaky) (S : Finset (Fin (bins I π)))
    (hS : S ⊆ common ∪ big) (h3 : 3 ≤ (S ∩ common).card) :
    (2 / 3 : ℝ) * S.card < ∑ b ∈ S, bfLoad I π b := by
  classical
  let T := S ∩ common
  have hT : T ⊆ S := Finset.inter_subset_left
  have hc := d44_common_average hn h T Finset.inter_subset_right h3
  have hbig (b : Fin (bins I π)) (hb : b ∈ S \ T) : (2 / 3 : ℝ) ≤ bfLoad I π b := by
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_union.mp (hS hs) with hCommon | hBig
    · exact (ht (Finset.mem_inter.mpr ⟨hs, hCommon⟩)).elim
    · linarith [h.big_load b hBig]
  have hb := Finset.sum_le_sum hbig
  simp only [Finset.sum_const, nsmul_eq_mul] at hb
  have hs := Finset.sum_sdiff hT (f := bfLoad I π)
  have he := Finset.card_sdiff_add_card_eq_card hT
  have heR : ((S \ T).card : ℝ) + (T.card : ℝ) = S.card := by exact_mod_cast he
  linarith

end BFAbsolute.DosaSgall
