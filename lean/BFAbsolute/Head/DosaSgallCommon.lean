import BFAbsolute.Head.DosaSgallBFWeight
import Mathlib.Data.List.Chain

/-! Actual-preload refusal and the terminal-large common-bin amortization
case of Dósa–Sgall Lemma 4.10(i) and Proposition 4.11(i). -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- A refusal at the actual arrival clock, not just a final-size comparison. -/
def RefusesAt (I : Instance) (π : Order I) (b : Fin (bins I π)) (j : Fin I.n) : Prop :=
  1 < load (stateAfter I π j.val) b.val + I.size (π j)

private theorem load_mono (I : Instance) (π : Order I) (b : ℕ) {t u : ℕ}
    (htu : t ≤ u) (hu : u ≤ I.n) : load (stateAfter I π t) b ≤ load (stateAfter I π u) b := by
  rw [load_eq_sum_receipts I π b t (htu.trans hu), load_eq_sum_receipts I π b u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

/-- Lemma 4.2(i) after the first two receipts. The two named earlier receipts
are already known to be refused by `a`; their distinctness and their real
arrival times are inputs. `b` is a common-sized bin and `j` is non-small. -/
theorem later_receipt_refused (I : Instance) (π : Order I) (a b : Fin (bins I π))
    (c d j : Fin I.n) (hcd : c ≠ d) (hcj : c < j) (hdj : d < j)
    (hc : finalDest I π c = b) (hd : finalDest I π d = b) (hj : finalDest I π j = b)
    (hRc : RefusesAt I π a c) (hRd : RefusesAt I π a d)
    (hsize : bfLoad I π b < 5 / 6) (hlarge : 1 / 6 < I.size (π j)) : RefusesAt I π a j := by
  have hcb : b.val = destAt I π c := (congrArg Fin.val hc).symm
  have hdb : b.val = destAt I π d := (congrArg Fin.val hd).symm
  have hjb : b.val = destAt I π j := (congrArg Fin.val hj).symm
  have hsub : {c, d, j} ⊆ receipts I π b.val I.n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h <;> subst i <;> exact mem_receipts.mpr ⟨Fin.isLt _, by assumption⟩
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => I.size (π i)) hsub
    (fun i _ _ => (I.size_pos (π i)).le)
  have hnot : c ∉ ({d, j} : Finset (Fin I.n)) := by simp [hcd, hcj.ne]
  rw [Finset.sum_insert hnot, Finset.sum_pair hdj.ne, ← load_eq_sum_receipts I π b.val I.n le_rfl] at h3
  change _ ≤ bfLoad I π b at h3
  have hold : 2 / 3 < load (stateAfter I π j.val) a.val := by
    by_contra! hn
    have hmc := load_mono I π a.val hcj.le j.isLt.le
    have hmd := load_mono I π a.val hdj.le j.isLt.le
    change 1 < load (stateAfter I π c.val) a.val + I.size (π c) at hRc
    change 1 < load (stateAfter I π d.val) a.val + I.size (π d) at hRd
    linarith only [hn, hmc, hmd, hRc, hRd, h3, hlarge, hsize]
  have hstep : load (stateAfter I π j.val) b.val + I.size (π j) ≤ bfLoad I π b := by
    have hm := load_mono I π b.val (Nat.succ_le_of_lt j.isLt) (le_rfl : I.n ≤ I.n)
    rw [stateAfter_succ I π j, load_step] at hm
    change load (stateAfter I π j.val) b.val + (if b.val = destAt I π j then I.size (π j) else 0) ≤ _ at hm
    rwa [if_pos hjb] at hm
  have hlow : load (stateAfter I π j.val) b.val < 2 / 3 := by linarith
  let s := stateAfter I π j.val
  have haopen : a.val < s.length := by
    by_contra! h
    have hz := load_eq_zero_of_ge s h
    change 2 / 3 < load s a.val at hold
    linarith
  have hbopen : b.val < s.length := by
    have hm := length_mono_between I π (show c.val + 1 ≤ j.val from Nat.succ_le_of_lt hcj) j.isLt.le
    rw [hcb]
    exact (destAt_lt I π c).trans_le hm
  change 1 < load s a.val + I.size (π j)
  by_contra! hfit
  cases ht : target s (I.size (π j)) with
  | none =>
    have he : destAt I π j = s.length := by simp [destAt, s, ht]
    omega
  | some k =>
    have he : destAt I π j = k.val := by simp [destAt, s, ht]
    let i : Fin s.length := ⟨a.val, haopen⟩
    have hi : s.get i + I.size (π j) ≤ 1 := by rwa [← load_eq_get s i]
    have hmax := ((target_eq_some_iff _ _ _).mp ht).2.1 i hi
    rw [← load_eq_get s i, ← load_eq_get s k] at hmax
    have hkb : k.val = b.val := he.symm.trans hjb.symm
    rw [hkb] at hmax
    change load s a.val ≤ load s b.val at hmax
    linarith

/-- Successive regular bins must supply two distinct, nonexceptional actual
receipts of the successor that were refused by the predecessor. -/
def ChargingEdge (I : Instance) (π : Order I) (E : Finset (Fin I.n))
    (a b : Fin (bins I π)) : Prop :=
  ∃ c d, c ≠ d ∧ c ∈ receipts I π b.val I.n \ E ∧ d ∈ receipts I π b.val I.n \ E ∧
    RefusesAt I π a c ∧ RefusesAt I π a d

/-- Bonus reserved for amortization in a regular bin. `E` is expressed in
positions of the fixed labelled order, so it cannot reserve one label twice. -/
noncomputable def retainedBonus (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (E : Finset (Fin I.n)) (b : Fin (bins I π)) : ℝ :=
  ∑ j ∈ receipts I π b.val I.n \ E, modifiedBonus I.size d₀ f₁ (π j)

/-- Lemma 4.10(i) from actual pre-arrival refusals and reserved labels. -/
theorem charge_successor (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (E : Finset (Fin I.n)) (a b : Fin (bins I π)) (hload : 2 / 3 ≤ bfLoad I π a)
    (hedge : ChargingEdge I π E a b) :
    1 ≤ (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b := by
  obtain ⟨c, d, hne, hc, hd, hRc, hRd⟩ := hedge
  have hmono (j : Fin I.n) (h : RefusesAt I π a j) : 1 < bfLoad I π a + I.size (π j) :=
    h.trans_le (add_le_add_right (load_mono I π a.val j.isLt.le le_rfl) _)
  exact amortize_successor (fun j => I.size (π j)) (fun j => modifiedBonus I.size d₀ f₁ (π j))
    (bfLoad I π a) (receipts I π b.val I.n) E c d hne hc hd hload (hmono c hRc) (hmono d hRd)
    (fun j _ => bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)

private theorem chain_sum {α : Type*} (scale bonus : α → ℝ) (a : α) (l : List α)
    (hedge : (a :: l).IsChain (fun x y => 1 ≤ scale x + bonus y))
    (hscale : ∀ b ∈ a :: l, 4 / 5 ≤ scale b) :
    ((a :: l).length : ℝ) - 1 / 5 + bonus a ≤ ((a :: l).map (fun b => scale b + bonus b)).sum := by
  induction l generalizing a with
  | nil =>
    have h := hscale a (by simp)
    simp
    linarith
  | cons b l ih =>
    obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp hedge
    have h := ih b hr (fun c hc => hscale c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons] at h ⊢
    linarith

private theorem sum_toFinset_eq {α : Type*} [DecidableEq α] (f : α → ℝ) (l : List α)
    (hn : l.Nodup) : (∑ b ∈ l.toFinset, f b) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), ih hl]
    rfl

/-- Proposition 4.11(i), terminal-large case: regular bins of final load at
least two thirds, in a nonempty duplicate-free charging chain. This already
accounts for the removal of the exceptional bonuses. It does not cover a
chain with a light predecessor or a light terminal bin. -/
theorem common_chain_charge (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (E : Finset (Fin I.n)) (a : Fin (bins I π)) (l : List (Fin (bins I π)))
    (hn : (a :: l).Nodup) (hload : ∀ b ∈ a :: l, 2 / 3 ≤ bfLoad I π b)
    (hchain : (a :: l).IsChain (ChargingEdge I π E)) :
    ((a :: l).toFinset.card : ℝ) - 1 / 5 ≤ ∑ b ∈ (a :: l).toFinset,
      ((6 / 5) * bfLoad I π b + retainedBonus I π d₀ f₁ E b) := by
  have he : (a :: l).IsChain (fun x y => 1 ≤ (6 / 5) * bfLoad I π x + retainedBonus I π d₀ f₁ E y) := by
    have aux (L : List (Fin (bins I π))) (hL : ∀ b ∈ L, 2 / 3 ≤ bfLoad I π b)
        (h : L.IsChain (ChargingEdge I π E)) :
        L.IsChain (fun x y => 1 ≤ (6 / 5) * bfLoad I π x + retainedBonus I π d₀ f₁ E y) := by
      induction L with
      | nil => simp
      | cons x L ih =>
        cases L with
        | nil => simp
        | cons y L =>
          obtain ⟨hxy, hh⟩ := List.isChain_cons_cons.mp h
          exact List.isChain_cons_cons.mpr ⟨charge_successor I π d₀ f₁ E x y (hL x (by simp)) hxy,
            ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) hh⟩
    exact aux _ hload hchain
  have h := chain_sum (fun b => (6 / 5) * bfLoad I π b) (retainedBonus I π d₀ f₁ E) a l he
    (fun b hb => by linarith [hload b hb])
  have hb : 0 ≤ retainedBonus I π d₀ f₁ E a := Finset.sum_nonneg fun j _ =>
    (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [sum_toFinset_eq _ _ hn, List.toFinset_card_of_nodup hn]
  linarith

/-- With no reserved labels, the common charge is the full actual BF weight. -/
theorem common_chain_full_charge (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (a : Fin (bins I π)) (l : List (Fin (bins I π)))
    (hn : (a :: l).Nodup) (hload : ∀ b ∈ a :: l, 2 / 3 ≤ bfLoad I π b)
    (hchain : (a :: l).IsChain (ChargingEdge I π ∅)) :
    ((a :: l).toFinset.card : ℝ) - 1 / 5 ≤ ∑ b ∈ (a :: l).toFinset, bfWeight I π d₀ f₁ b := by
  have h (b : Fin (bins I π)) : (6 / 5) * bfLoad I π b + retainedBonus I π d₀ f₁ ∅ b =
      bfWeight I π d₀ f₁ b := by
    rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl]
    simp [bfWeight, retainedBonus, itemWeight, Finset.sum_add_distrib, Finset.mul_sum]
  simpa only [h] using common_chain_charge I π d₀ f₁ ∅ a l hn hload hchain

/-- Conditional non-residue splice in the regular, all-loads-at-least-two-thirds
case. `B`, `S`, and `a :: l` must be a disjoint covering by actual bins, and
`hsmall` describes the dedicated/huge-first H-family. `hW` is supplied by
the offline charging bound for these same designated labels. -/
theorem cap_of_regular_large_nonresidue (I : Instance) (π : Order I) (d₀ f₁ : Option (Label I))
    (B S : Finset (Fin (bins I π))) (a : Fin (bins I π)) (l : List (Fin (bins I π)))
    (hBS : Disjoint B S) (hBC : Disjoint (B ∪ S) (a :: l).toFinset)
    (hcover : B ∪ S ∪ (a :: l).toFinset = Finset.univ)
    (hbig : ∀ b ∈ B, 5 / 6 ≤ bfLoad I π b)
    (hsmall : (d₀ = none ∧ S.Nonempty) ∨
      ∃ b₀ ∈ S, ∃ j, SmallSingleton I π b₀ j ∧ d₀ = some (π j) ∧ 3 ≤ S.card)
    (hH : ∀ b ∈ S, ReceivesH I π d₀ f₁ b)
    (hn : (a :: l).Nodup) (hload : ∀ b ∈ a :: l, 2 / 3 ≤ bfLoad I π b)
    (hchain : (a :: l).IsChain (ChargingEdge I π ∅))
    (hW : (∑ i : Label I, itemWeight I.size d₀ f₁ i) ≤ (17 / 10 : ℝ) * (opt I : ℝ))
    (hres : opt I % 10 ≠ 7) : bins I π ≤ (17 * opt I) / 10 := by
  classical
  have hcount : (B.card : ℝ) + S.card + (a :: l).toFinset.card = (bins I π : ℝ) := by
    exact_mod_cast (show B.card + S.card + (a :: l).toFinset.card = bins I π by
      rw [← Finset.card_union_of_disjoint hBS, ← Finset.card_union_of_disjoint hBC, hcover]
      simp)
  have hwt : (∑ b ∈ B, bfWeight I π d₀ f₁ b) + (∑ b ∈ S, bfWeight I π d₀ f₁ b) +
      (∑ b ∈ (a :: l).toFinset, bfWeight I π d₀ f₁ b) = ∑ i : Label I, itemWeight I.size d₀ f₁ i := by
    rw [← Finset.sum_union hBS, ← Finset.sum_union hBC, hcover, sum_bfWeight]
  have hB := big_bfWeight I π d₀ f₁ B hbig
  have hS : (S.card : ℝ) < ∑ b ∈ S, bfWeight I π d₀ f₁ b := by
    rcases hsmall with ⟨rfl, hne⟩ | ⟨b₀, hb₀, j, hs, rfl, hc⟩
    · exact bfWeight_of_no_d0_strict I π f₁ S hne hH
    · exact bfWeight_of_d0 I π f₁ S b₀ j hs hb₀ hc hH
  have hC := common_chain_full_charge I π d₀ f₁ a l hn hload hchain
  have hlow : (bins I π : ℝ) - 2 / 10 < ∑ i : Label I, itemWeight I.size d₀ f₁ i := by
    linarith only [hcount, hwt, hB, hS, hC]
  by_contra hbad
  exact hres (residual_of_weight (bins I π) (opt I) _ hbad hlow hW).2

end BFAbsolute.DosaSgall
