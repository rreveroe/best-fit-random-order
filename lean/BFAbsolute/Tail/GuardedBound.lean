import BFAbsolute.Tail.GuardFamilies
import BFAbsolute.Tail.Observation

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

namespace NearCell

variable {I : Instance} (e : NearCell I) (π : Order I)

/-- A total map of core slot to pre-arrival time, with the end sentinel. -/
def coreTime (t : ℕ) : ℕ :=
  if h : t < (coreLabels I).card then (e.coreArrival π ⟨t,h⟩).val else I.n

theorem coreTime_lt {a b : ℕ} (hs : a < b) (hb : b ≤ (coreLabels I).card) :
    e.coreTime π a < e.coreTime π b := by
  have ha := hs.trans_le hb
  by_cases hl : b < (coreLabels I).card
  · rw [coreTime, coreTime, dif_pos ha, dif_pos hl]
    exact (e.coreArrival π).strictMono (show (⟨a, ha⟩ : Fin (coreLabels I).card) < ⟨b, hl⟩ from hs)
  · rw [coreTime, coreTime, dif_pos ha, dif_neg hl]
    exact (e.coreArrival π _).isLt

theorem coreTime_le_input (a : ℕ) : e.coreTime π a ≤ I.n := by
  unfold coreTime
  split
  · exact (e.coreArrival π _).isLt.le
  · exact le_rfl

theorem coreTime_mono : Monotone (e.coreTime π) := by
  intro a b hab
  by_cases h : b ≤ (coreLabels I).card
  · rcases lt_or_eq_of_le hab with hab | rfl
    · exact (e.coreTime_lt π hab h).le
    · exact le_rfl
  · have h' : ¬ b < (coreLabels I).card := by omega
    have he : e.coreTime π b = I.n := dif_neg h'
    rw [he]
    exact e.coreTime_le_input π a

private theorem core_guard_local {g : ℕ} (hG : GuardHere I π (e.observation π) g)
    (hcut : dustCut I π ≤ e.observation π) {r : Option (Fin I.n)} (hr : ReserveAdmissible I π r)
    {a b : ℕ} (ha : (coreLabels I).card - e.suffixLength ≤ a) (hab : a ≤ b) (hb : b < (coreLabels I).card)
    (h : waitingEligible (e.slotFlags (projectOrder I (coreLabels I) π)) a b) :
    (atLoad I π g (e.coreTime π a) ≤ e.stock.u ∧ e.stock.u < atLoad I π g (e.coreTime π b)) ∨
      ∃ j : Fin I.n, e.coreTime π a ≤ j.val ∧ j.val ≤ e.coreTime π b ∧ Pays I π r j := by
  let x := e.coreArrival π ⟨a, hab.trans_lt hb⟩
  let w := e.coreArrival π ⟨b, hb⟩
  have hta : e.coreTime π a = x.val := dif_pos (hab.trans_lt hb)
  have htb : e.coreTime π b = w.val := dif_pos hb
  have ho : e.observation π ≤ x.val := (e.observation_le_coreArrival_iff π _).mpr ha
  rw [hta, htb]
  rcases h with ⟨hLT, hl, hm⟩ | ⟨hseed, hcase⟩
  · change (1 / 2 < coreSizeAt (projectOrder I (coreLabels I) π) a ∧
      coreSizeAt (projectOrder I (coreLabels I) π) a ≤ e.stock.u) at hl
    change (Medium (coreSizeAt (projectOrder I (coreLabels I) π) b) ∧
      coreSizeAt (projectOrder I (coreLabels I) π) b ≤ 1 - e.stock.u) at hm
    have hl' := e.coreArrival_size π ⟨a, hab.trans_lt hb⟩
    have hm' := e.coreArrival_size π ⟨b, hb⟩
    change itemSize I π x = _ at hl'
    change itemSize I π w = _ at hm'
    rw [← hl'] at hl
    rw [← hm'] at hm
    exact guard_lt_interval hG hcut hr x w ((e.coreArrival π).strictMono hLT) ho e.stock.u hl.1 hl.2 hm.1 hm.2
  · let y := e.coreArrival π ⟨a + 1, by omega⟩
    let z := e.coreArrival π ⟨a + 2, hseed.trans hb⟩
    have hxy : x < y := (e.coreArrival π).strictMono (show a < a + 1 by omega)
    have hyz : y < z := (e.coreArrival π).strictMono (show a + 1 < a + 2 by omega)
    have hzw : z < w := (e.coreArrival π).strictMono hseed
    have heₓ : coreSizeAt (projectOrder I (coreLabels I) π) a = itemSize I π x := (e.coreArrival_size π ⟨a, hab.trans_lt hb⟩).symm
    have heᵧ : coreSizeAt (projectOrder I (coreLabels I) π) (a + 1) = itemSize I π y := (e.coreArrival_size π ⟨a + 1, by omega⟩).symm
    have he_z : coreSizeAt (projectOrder I (coreLabels I) π) (a + 2) = itemSize I π z := (e.coreArrival_size π ⟨a + 2, hseed.trans hb⟩).symm
    have he_w : coreSizeAt (projectOrder I (coreLabels I) π) b = itemSize I π w := (e.coreArrival_size π ⟨b,hb⟩).symm
    simp only [slotFlags, sizeFlags, heₓ, heᵧ, he_z, he_w] at hcase
    have h (hx : Medium (itemSize I π x)) (hy : Medium (itemSize I π y))
        (hz : Medium (itemSize I π z)) (hw : Medium (itemSize I π w))
        (hxyg : itemSize I π x + itemSize I π y + itemSize I π x ≤ 1)
        (hyzg : itemSize I π y + itemSize I π z + itemSize I π x ≤ 1)
        (hxyw : itemSize I π x + itemSize I π y + itemSize I π w ≤ 1)
        (hyzw : itemSize I π y + itemSize I π z + itemSize I π w ≤ 1) :
        ∃ j : Fin I.n, x ≤ j ∧ j ≤ w ∧ Pays I π r j :=
      guard_seed_interval hG hcut hr x y z w hxy hyz hzw ho hx hy hz hw
        (fun _ hj h' => e.dust_between_coreArrival π (by rfl) hj h')
        (fun _ hj h' => e.dust_between_coreArrival π (by rfl) hj h') hxyg hyzg hxyw hyzw
    have hm := e.stock.triples.m_bounds.1
    right
    rcases hcase with ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩, ⟨hw, hw'⟩⟩ |
      ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩, ⟨hw, hw'⟩⟩ |
      ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩, ⟨hw, hw'⟩⟩ |
      ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩, ⟨hw, hw'⟩⟩ <;>
      exact h hx hy hz hw (by linarith only [hx', hy', hz', hw', hm]) (by linarith only [hx', hy', hz', hw', hm])
        (by linarith only [hx', hy', hz', hw', hm]) (by linarith only [hx', hy', hz', hw', hm])

private theorem reservation_exists (I : Instance) (π : Order I) :
    ∃ r : Option (Fin I.n), ReserveAdmissible I π r ∧ (∀ j, r = some j → GuardLedger.OldCore I π j) ∧
      (∀ c : Fin I.n, c.val + 1 = dustCut I π → debit I π (1 / 4) ≤
        4 / 3 * atLoad I π (destAt I π c) (dustCut I π) + GuardLedger.reserveHalf r) := by
  classical
  by_cases hz : dustCut I π = 0
  · exact ⟨none, fun j h => by contradiction, fun j h => by contradiction,
      fun c hc => by omega⟩
  obtain ⟨c, hc, _, _⟩ := cutTime_nonempty I π (1 / 4) hz
  have same (j : Fin I.n) (hj : j.val + 1 = dustCut I π) : j = c := by
    change c.val + 1 = dustCut I π at hc
    exact Fin.ext (by omega)
  by_cases h : debit I π (1 / 4) ≤ 4 / 3 * atLoad I π (destAt I π c) (dustCut I π)
  · refine ⟨none, fun j hj => by contradiction, fun j hj => by contradiction, fun j hj => ?_⟩
    rw [same j hj, GuardLedger.reserveHalf_none, add_zero]
    exact h
  · obtain ⟨j, hj, hd, hcore, _, hpre, _, hcover, _⟩ := first_receipt I π c hc (lt_of_not_ge h)
    have hload : 0 ≤ atLoad I π (destAt I π c) (dustCut I π) := atLoad_nonneg _ _ _ _
    have hb : destAt I π j < oldAtCut I π := by
      rw [hd]
      change destAt I π c < (stateAfter I π (cutTime I π (1 / 4))).length
      rw [← hc]
      exact destAt_lt I π c
    have hhalf : preLoad I π j ≤ 1 / 2 := by
      have hdebit : debit I π (1 / 4) ≤ 1 / 2 := by rcases debit_eq_zero_or_half I π (1 / 4) with h' | h' <;> linarith only [h']
      change preLoad I π j = atLoad I π (destAt I π c) (dustCut I π) at hpre
      linarith only [lt_of_not_ge h, hdebit, hpre]
    refine ⟨some j, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · cases Option.some.inj hi
      exact ⟨hj, hb, hhalf⟩
    · cases Option.some.inj hi
      exact ⟨hj, hb, hcore⟩
    · rw [same i hi, GuardLedger.reserveHalf_some]
      exact hcover

/-- ABS-T-GUARD: the actual guarded BF branch with the full real-size suffix
score. There is no probability condition in this inequality. -/
theorem guarded_bound (hg : e.HasGuard π) :
    (bins I π : ℝ) ≤ guardedCost (opt I : ℝ) e.band.pay (clipped I e.band.pay π) (e.suffixScore π : ℝ) := by
  obtain ⟨hcut, g, _, hhalf, hfinal⟩ := hg
  let hG : GuardHere I π (e.observation π) g := ⟨hhalf, hfinal⟩
  obtain ⟨r, hr, hold, hcover⟩ := reservation_exists I π
  let n := (coreLabels I).card
  let l := n - e.suffixLength
  have hlen : l + e.suffixLength = n := Nat.sub_add_cancel e.suffixLength_le
  let p := waitingEligible (e.slotFlags (projectOrder I (coreLabels I) π))
  have hp : IntervalPack p n l (e.suffixScore π) := by
    have h := (earliest_finish_optimal p (l + e.suffixLength) l e.suffixLength (by omega)).1
    change IntervalPack p (l + e.suffixLength) l (e.suffixScore π) at h
    rwa [hlen] at h
  let t := e.coreTime π
  let H := fun j => atLoad I π g (t j)
  have hm : Monotone H := fun _ j hj => atLoad_mono I π (e.coreTime_mono π hj) (e.coreTime_le_input π j)
  obtain ⟨S, hS, hcount, _⟩ := paid_family t H e.stock.u (fun _ _ => e.coreTime_lt π) hm hp
    (fun _ _ ha hab hb he => e.core_guard_local π hG hcut hr ha hab hb he)
  have hcapacity := GuardLedger.payment_capacity I π r hold S (fun j hj => pays_of_original (hS j hj).2)
  have hc : (e.suffixScore π : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hcount
  exact GuardLedger.guarded_bound_of_payment I π e.band.pay (e.suffixScore π) (GuardLedger.reserveHalf r)
    (by linarith only [hcapacity, hc]) (GuardLedger.reserveHalf_eq_zero_of_empty_cut hold) hcover

end NearCell

end

end BFAbsolute.Tail
