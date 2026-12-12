import BFAbsolute.Cut.Return

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

private theorem load_le_final (I : Instance) (π : Order I) (b t : ℕ) (ht : t ≤ I.n) :
    load (stateAfter I π t) b ≤ load (stateAfter I π I.n) b := by
  rw [load_eq_sum_receipts I π b t ht, load_eq_sum_receipts I π b I.n le_rfl]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi', hdest⟩ := mem_receipts.mp hi
    exact mem_receipts.mpr ⟨hi'.trans_le ht, hdest⟩
  · intro i _ _
    exact (I.size_pos (π i)).le

/-- Dósa–Sgall Lemma 2.1(iii). If two bins end at load at most 2/3,
the later bin consists of a singleton or has a huge opener. The conclusions
name actual arrivals and the strict 1/2 boundary. -/
theorem two_light_bins (I : Instance) (π : Order I) (b c : Fin (bins I π))
    (hbc : b.val < c.val)
    (hb : load (stateAfter I π I.n) b.val ≤ 2 / 3)
    (hc : load (stateAfter I π I.n) c.val ≤ 2 / 3) :
    ∃ i ∈ receipts I π c.val I.n,
      (∀ j ∈ receipts I π c.val I.n, i ≤ j) ∧
      (receipts I π c.val I.n = {i} ∨ 1 / 2 < I.size (π i)) := by
  classical
  let S := receipts I π c.val I.n
  have hS : S.Nonempty := by
    by_contra hn
    have hpos : 0 < load (stateAfter I π I.n) c.val := load_pos_of_lt I π I.n _ c.isLt
    rw [load_eq_sum_receipts I π c.val I.n le_rfl] at hpos
    change 0 < ∑ j ∈ S, I.size (π j) at hpos
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hpos
    exact (lt_irrefl 0) hpos
  let i := S.min' hS
  have hiS : i ∈ S := Finset.min'_mem _ _
  have hmin : ∀ j ∈ S, i ≤ j := Finset.min'_le _
  refine ⟨i, hiS, hmin, ?_⟩
  by_cases hi : 1 / 2 < I.size (π i)
  · exact Or.inr hi
  apply Or.inl
  by_contra hn
  have hdest : c.val = destAt I π i := (mem_receipts.mp hiS).2
  have hEmpty : receipts I π c.val i.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hlt, hjd⟩ := mem_receipts.mp hj
    exact (not_lt_of_ge (hmin j (mem_receipts.mpr ⟨j.isLt, hjd⟩))) hlt
  have h0 : preLoad I π i = 0 := by
    rw [preLoad, ← hdest, load_eq_sum_receipts I π c.val i.val i.isLt.le, hEmpty, Finset.sum_empty]
  have hnone := target_none_of_preLoad_zero I π i h0
  have hlen : (stateAfter I π i.val).length = c.val := by
    rw [hdest]
    simp [destAt, hnone]
  let B : Fin (stateAfter I π i.val).length := ⟨b.val, by rw [hlen]; exact hbc⟩
  have hre := (target_eq_none_iff _ _).mp hnone B
  have hbload : load (stateAfter I π i.val) b.val ≤ 2 / 3 := (load_le_final I π b.val i.val i.isLt.le).trans hb
  rw [← load_eq_get _ B] at hre
  have hx : 1 / 3 < I.size (π i) := by linarith only [hre, hbload]
  have hErase : (S.erase i).Nonempty := by
    by_contra he
    apply hn
    change S = {i}
    rw [← Finset.insert_erase hiS, Finset.not_nonempty_iff_eq_empty.mp he, Finset.insert_empty]
  let j := (S.erase i).min' hErase
  obtain ⟨hjne, hjS⟩ := Finset.mem_erase.mp (Finset.min'_mem _ hErase)
  have hij : i < j := lt_of_le_of_ne (hmin j hjS) hjne.symm
  have hBefore : receipts I π c.val j.val = {i} := by
    ext a
    rw [mem_receipts, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, had⟩
      by_contra hne
      have haE : a ∈ S.erase i := Finset.mem_erase.mpr ⟨hne, mem_receipts.mpr ⟨a.isLt, had⟩⟩
      exact (not_lt_of_ge (Finset.min'_le _ _ haE)) ha
    · rintro rfl
      exact ⟨hij, hdest⟩
  have hjdest : c.val = destAt I π j := (mem_receipts.mp hjS).2
  have hjLoad : preLoad I π j = I.size (π i) := by
    rw [preLoad, ← hjdest, load_eq_sum_receipts I π c.val j.val j.isLt.le, hBefore, Finset.sum_singleton]
  have hL : (stateAfter I π i.val).length ≤ (stateAfter I π j.val).length :=
    length_mono_between I π hij.le j.isLt.le
  let B' : Fin (stateAfter I π j.val).length := ⟨b.val, B.isLt.trans_le hL⟩
  have hB' : B'.val ≠ destAt I π j := by rw [← hjdest]; exact hbc.ne
  have hre' := low_destination_rejected_elsewhere I π j (hjLoad ▸ le_of_not_gt hi) B' hB'
  rw [← load_eq_get _ B'] at hre'
  have hy : 1 / 3 < I.size (π j) := by
    have hbl := (load_le_final I π b.val j.val j.isLt.le).trans hb
    linarith only [hre', hbl]
  have hSub : ({i, j} : Finset (Fin I.n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hiS, Finset.singleton_subset_iff.mpr hjS⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => I.size (π a)) hSub
    (fun a _ _ => (I.size_pos (π a)).le)
  rw [Finset.sum_insert (by simpa using hjne.symm), Finset.sum_singleton] at hsum
  rw [load_eq_sum_receipts I π c.val I.n le_rfl] at hc
  change (∑ a ∈ S, I.size (π a)) ≤ _ at hc
  linarith only [hx, hy, hc, hsum]

/-- Dósa–Sgall Lemma 4.4(i), for every subset of at least two actual final
bins, without a normalized-trace premise. -/
theorem sum_actual_load_gt_half_card (I : Instance) (π : Order I)
    (S : Finset (Fin (bins I π))) (hS : 2 ≤ S.card) :
    (S.card : ℝ) / 2 < ∑ b ∈ S, load (stateAfter I π I.n) b.val := by
  classical
  let L (b : Fin (bins I π)) := load (stateAfter I π I.n) b.val
  have hpair (b c : Fin (bins I π)) (h : b ≠ c) : 1 < L b + L c := by
    have hp := pair_load_gt_one I π I.n le_rfl b c h
    rw [← load_eq_get _ b, ← load_eq_get _ c] at hp
    exact hp
  let K := (S.card : ℝ)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image S L hne
  have hOther : (S.erase b).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hb]
    omega
  obtain ⟨c, hc⟩ := hOther
  have hcS := Finset.mem_of_mem_erase hc
  have hbc := (Finset.mem_erase.mp hc).1
  let T := (S.erase b).erase c
  have hl (j : Fin (bins I π)) (hj : j ∈ T) : (1 / 2 : ℝ) ≤ L j := by
    have hj' : j ∈ S.erase b := Finset.mem_of_mem_erase hj
    rcases le_total (1 / 2 : ℝ) (L b) with h | h
    · exact h.trans (hmin j (Finset.mem_of_mem_erase hj'))
    · have hp := hpair j b (Finset.mem_erase.mp hj').1
      linarith only [h, hp]
  have hcT : T.card = S.card - 2 := by
    rw [show T = _ by rfl, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb]
    omega
  have hrealT : (T.card : ℝ) = K - 2 := by rw [hcT, Nat.cast_sub hS]; rfl
  have hvol := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul, hrealT] at hvol
  have hdecomp : (∑ j ∈ T, L j) + L c + L b = ∑ j ∈ S, L j := by
    rw [show T = _ by rfl, Finset.sum_erase_add _ _ hc, Finset.sum_erase_add _ _ hb]
  change K / 2 < ∑ b ∈ S, L b
  linarith only [hvol, hdecomp, hpair c b hbc]

/-- The arrival of any label assigned to a later bin follows the first
receipt of an earlier bin. With adjacent receipts in that earlier bin and
exactly two in total, both precede the later arrival. -/
theorem adjacent_receipts_before_later_bin (I : Instance) (π : Order I) (i j z : Fin I.n)
    (hij : j.val = i.val + 1) (hTwo : receipts I π (destAt I π i) I.n = {i, j})
    (hlater : destAt I π i < destAt I π z) : j.val < z.val := by
  let b := destAt I π i
  have hdest : destAt I π z ≤ (stateAfter I π z.val).length := by
    cases he : target (stateAfter I π z.val) (I.size (π z)) with
    | none => simp [destAt, he]
    | some q => simp only [destAt, he, Option.map_some, Option.getD_some]; exact q.isLt.le
  have hex : b < (stateAfter I π z.val).length := hlater.trans_le hdest
  have hp := load_pos_of_lt I π z.val b hex
  rw [load_eq_sum_receipts I π b z.val z.isLt.le] at hp
  have hn : (receipts I π b z.val).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hp
    exact (lt_irrefl _) hp
  obtain ⟨a, ha⟩ := hn
  obtain ⟨haz, had⟩ := mem_receipts.mp ha
  have ha' : a ∈ receipts I π b I.n := mem_receipts.mpr ⟨a.isLt, had⟩
  have hzj : z ≠ j := by
    intro he
    have hmem : j ∈ receipts I π (destAt I π i) I.n := by rw [hTwo]; simp
    have hd : b = destAt I π j := (mem_receipts.mp hmem).2
    rw [he, ← hd] at hlater
    exact (lt_irrefl _) hlater
  change a ∈ receipts I π (destAt I π i) I.n at ha'
  rw [hTwo, Finset.mem_insert, Finset.mem_singleton] at ha'
  rcases ha' with h | h
  · rw [h] at haz
    have hzj' : z.val ≠ j.val := fun he => hzj (Fin.ext he)
    omega
  · exact h ▸ haz

/-- Safe parity sublemma for two-items from H-free bins, with the offline
H-witness incompatibility made explicit. It is the two-row argument in
Appendix E.1, not an assertion that arbitrary two-items are H-free. -/
theorem two_items_separated_by_H_witnesses (I : Instance) (π : Order I) {k : ℕ}
    (pack : Label I → Fin k) (hp : ∀ r, rowLoad I pack r ≤ 1)
    (H : Label I → Prop) (hH : ∀ r, ∃ a, H a ∧ pack a = r)
    (hHpair : ∀ a b, H a → H b → a ≠ b → 1 < I.size a + I.size b)
    (i j z : Fin I.n) (hiH : ¬ H (π i)) (hjH : ¬ H (π j)) (hzH : ¬ H (π z))
    (hij : j.val = i.val + 1) (hTwo : receipts I π (destAt I π i) I.n = {i, j})
    (hlater : destAt I π i < destAt I π z) (hsep : pack (π i) ≠ pack (π j))
    (hRefusal : ∀ a : Fin I.n, j.val < a.val →
      1 < load (stateAfter I π I.n) (destAt I π i) + I.size (π a)) :
    pack (π i) ≠ pack (π z) := by
  classical
  intro hsame
  have hjz := adjacent_receipts_before_later_bin I π i j z hij hTwo hlater
  have hnij : i ≠ j := by intro he; rw [he] at hij; omega
  have hniz : i ≠ z := by intro he; rw [he] at hlater; exact (lt_irrefl _) hlater
  have hv0 := hRefusal z hjz
  rw [load_eq_sum_receipts I π _ _ le_rfl, hTwo, Finset.sum_pair hnij] at hv0
  obtain ⟨d, hdH, hdrow⟩ := hH (pack (π i))
  obtain ⟨e, heH, herow⟩ := hH (pack (π j))
  have hde : d ≠ e := by
    intro h
    exact hsep (hdrow.symm.trans ((congrArg pack h).trans herow))
  have hd_i : π i ≠ d := fun h => hiH (h ▸ hdH)
  have hd_z : π z ≠ d := fun h => hzH (h ▸ hdH)
  have he_j : π j ≠ e := fun h => hjH (h ▸ heH)
  have hsub₁ : ({π i, π z, d} : Finset (Label I)) ⊆ Finset.univ.filter (fun a => pack a = pack (π i)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simp
    · simp [hsame.symm]
    · simp [hdrow]
  have hsub₂ : ({π j, e} : Finset (Label I)) ⊆ Finset.univ.filter (fun a => pack a = pack (π j)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp
    · simp [herow]
  have hvol₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub₁
    (fun a _ _ => (I.size_pos a).le)
  have hvol₂ := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub₂
    (fun a _ _ => (I.size_pos a).le)
  rw [Finset.sum_insert (by simp [π.injective.ne hniz, hd_i]), Finset.sum_pair hd_z] at hvol₁
  rw [Finset.sum_pair he_j] at hvol₂
  have hiBound := hvol₁.trans (hp (pack (π i)))
  have hjBound := hvol₂.trans (hp (pack (π j)))
  linarith only [hiBound, hjBound, hv0, hHpair d e hdH heH hde]

end BFAbsolute.DosaSgall
