import BFAbsolute.Prefix.Clip
import BFAbsolute.Tail.Join
import BFAbsolute.Tail.Reserve

namespace BFAbsolute.Tail.GuardLedger

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

local notation "Q" => (1 / 4 : ℝ)

def fullNewIndices (I : Instance) (π : Order I) : Finset ℕ :=
  (newIndices I π Q).filter fun b => binUnits I π Q b I.n = 3

def fullNew (I : Instance) (π : Order I) : ℝ := (fullNewIndices I π).card

def newPrice (I : Instance) (π : Order I) : ℝ :=
  ∑ j : Fin I.n with oldCount I π Q ≤ destAt I π j, price Q (I.size (π j))

theorem newPrice_eq_postcut (I : Instance) (π : Order I) :
    newPrice I π = ∑ j : Fin I.n with cutTime I π Q ≤ j.val ∧ oldCount I π Q ≤ destAt I π j,
      price Q (I.size (π j)) := by
  unfold newPrice
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨cut_le_of_new_bin_receipt I π Q _ h j rfl, h⟩, And.right⟩

theorem binUnits_mono (I : Instance) (π : Order I) (q : ℝ) (b : ℕ) :
    Monotone (binUnits I π q b) := by
  intro t u htu
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun _ _ _ => Nat.zero_le _)

theorem binUnits_succ (I : Instance) (π : Order I) (q : ℝ) (b : ℕ) (j : Fin I.n) :
    binUnits I π q b (j.val + 1) = binUnits I π q b j.val +
      if b = destAt I π j then priceUnits q (I.size (π j)) else 0 := by
  classical
  simp only [binUnits, receipts, Finset.sum_filter]
  rw [positions_succ, Finset.sum_insert (by simp), add_comm]

theorem quarter_binUnits_le_three (I : Instance) (π : Order I) (b t : ℕ) (ht : t ≤ I.n) :
    binUnits I π Q b t ≤ 3 := by
  have hvol : load (stateAfter I π t) b ≤ 1 := by
    by_cases hb : b < (stateAfter I π t).length
    · let i : Fin (stateAfter I π t).length := ⟨b, hb⟩
      rw [load_eq_get _ i]
      exact ((prefix_invariant I π t).1 _ (List.get_mem _ _)).2
    · rw [load_eq_zero_of_ge _ (Nat.le_of_not_gt hb)]
      norm_num
  apply row_units_le_three _ _ Q le_rfl (fun i _ => I.size_pos (π i))
  rwa [← load_eq_sum_receipts I π b t ht]

private theorem core_units_pos (x : ℝ) (hx : Q < x) : 0 < priceUnits Q x := by
  unfold priceUnits
  rw [if_neg (not_le.mpr hx)]
  split <;> omega

private theorem new_binUnits_pos (I : Instance) (π : Order I) {b : ℕ}
    (hb : b ∈ newIndices I π Q) : 0 < binUnits I π Q b I.n := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hb
  obtain ⟨j, hj, hcore, _⟩ := new_first_core I π Q b lo hi
  exact (core_units_pos _ hcore).trans_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le (priceUnits Q (I.size (π i)))) hj)

private theorem dest_lt_final (I : Instance) (π : Order I) (j : Fin I.n) :
    destAt I π j < bins I π :=
  (destAt_lt I π j).trans_le (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)

private theorem new_units_eq (I : Instance) (π : Order I) :
    (∑ b ∈ newIndices I π Q, binUnits I π Q b I.n) =
      ∑ j : Fin I.n with oldCount I π Q ≤ destAt I π j, priceUnits Q (I.size (π j)) := by
  let S := Finset.univ.filter fun j : Fin I.n => oldCount I π Q ≤ destAt I π j
  have hg (j : Fin I.n) (hj : j ∈ S) : destAt I π j ∈ newIndices I π Q :=
    Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, dest_lt_final I π j⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg (fun j => priceUnits Q (I.size (π j)))]
  apply Finset.sum_congr rfl
  intro b hb
  have hbl := (Finset.mem_Ico.mp hb).1
  have he : receipts I π b I.n = S.filter (fun j => destAt I π j = b) := by
    ext j
    simp only [mem_receipts, j.isLt, true_and, S, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro rfl
      exact ⟨hbl, rfl⟩
    · exact fun h => h.2.symm
  rw [binUnits, he]

/-- Exact count, with both corrections computed from the actual final new bins. -/
theorem new_count_eq (I : Instance) (π : Order I) :
    ((newIndices I π Q).card : ℝ) = newPrice I π - fullNew I π / 2 + debit I π Q := by
  classical
  let N := newIndices I π Q
  let u := fun b => binUnits I π Q b I.n
  have hp (b : ℕ) (hb : b ∈ N) :
      (2 : ℕ) + (if u b = 3 then 1 else 0) = u b + (if u b < 2 then 1 else 0) := by
    have hlo := new_binUnits_pos I π hb
    have hhi := quarter_binUnits_le_three I π b I.n le_rfl
    change 0 < u b at hlo
    change u b ≤ 3 at hhi
    split_ifs <;> omega
  have h := Finset.sum_congr rfl hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const] at h
  simp only [nsmul_eq_mul, Nat.mul_one] at h
  change N.card * 2 + (fullNewIndices I π).card =
    (∑ b ∈ newIndices I π Q, binUnits I π Q b I.n) + (lowNew I π Q).card at h
  rw [new_units_eq] at h
  have hr : (N.card : ℝ) * 2 + fullNew I π =
      (↑(∑ j : Fin I.n with oldCount I π Q ≤ destAt I π j, priceUnits Q (I.size (π j))) : ℝ) +
        (lowNew I π Q).card := by
    unfold fullNew
    exact_mod_cast h
  have hs : newPrice I π =
      (↑(∑ j : Fin I.n with oldCount I π Q ≤ destAt I π j, priceUnits Q (I.size (π j))) : ℝ) / 2 := by
    simp only [newPrice, price, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  change (N.card : ℝ) = _
  unfold debit
  linarith

private theorem price_partition (I : Instance) (π : Order I) (q : ℝ) :
    totalPrice I q = prefixPrice I π q + oldReturnPrice I π q +
      ∑ j : Fin I.n with oldCount I π q ≤ destAt I π j, price q (I.size (π j)) := by
  classical
  let f : Fin I.n → ℝ := fun j => price q (I.size (π j))
  have hsum : ∑ j, f j = totalPrice I q := Equiv.sum_comp π (fun i => price q (I.size i))
  let t := cutTime I π q
  let b := oldCount I π q
  have hsplit (j : Fin I.n) : f j =
      ((if j.val < t then f j else 0) +
       (if t ≤ j.val ∧ destAt I π j < b then f j else 0)) +
       (if b ≤ destAt I π j then f j else 0) := by
    by_cases ht : j.val < t
    · have hb : destAt I π j < b := (destAt_lt I π j).trans_le
        (length_mono_between I π (Nat.succ_le_of_lt ht) (cutTime_le I π q))
      simp [ht, not_le.mpr ht, not_le.mpr hb]
    · have ht' := Nat.le_of_not_gt ht
      by_cases hb : b ≤ destAt I π j
      · simp [ht, ht', hb, not_lt_of_ge hb]
      · simp [ht, ht', hb, lt_of_not_ge hb]
  rw [← hsum]
  calc
    ∑ j, f j = ∑ j, (((if j.val < t then f j else 0) +
      (if t ≤ j.val ∧ destAt I π j < b then f j else 0)) + (if b ≤ destAt I π j then f j else 0)) :=
      Finset.sum_congr rfl fun j _ => hsplit j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
      rfl

/-- Exact form of the cut ledger, refined by full-price new-bin completions. -/
theorem bins_eq (I : Instance) (π : Order I) :
    (bins I π : ℝ) = (oldCount I π Q : ℝ) + totalPrice I Q - prefixPrice I π Q -
      oldReturnPrice I π Q - fullNew I π / 2 + debit I π Q := by
  have hle : oldCount I π Q ≤ bins I π := length_mono_between I π (cutTime_le I π Q) le_rfl
  have hcard : ((newIndices I π Q).card : ℝ) = (bins I π : ℝ) - oldCount I π Q := by
    rw [newIndices, Nat.card_Ico, Nat.cast_sub hle]
  have h := new_count_eq I π
  rw [hcard] at h
  have hp : totalPrice I Q = prefixPrice I π Q + oldReturnPrice I π Q + newPrice I π :=
    price_partition I π Q
  linarith

private theorem prefix_volume (I : Instance) (π : Order I) (t : ℕ) (ht : t ≤ I.n) :
    (stateAfter I π t).sum = ∑ j ∈ positions I t, I.size (π j) := by
  induction t with
  | zero => simp [positions, stateAfter, runFrom]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change (stateAfter I π (j.val + 1)).sum = ∑ i ∈ positions I (j.val + 1), I.size (π i)
    rw [stateAfter_succ, sum_step, ih (by omega), positions_succ, Finset.sum_insert (by simp), add_comm]

/-- The counting step only: local forcing and construction of the payments are external. -/
theorem guarded_bound_of_payment (I : Instance) (π : Order I) (p Y reserve : ℝ)
    (hpay : oldReturnPrice I π Q - reserve + fullNew I π / 2 ≥ (Y - 1) / 2)
    (hzero : cutTime I π Q = 0 → reserve = 0)
    (hcover : ∀ c : Fin I.n, c.val + 1 = cutTime I π Q →
      debit I π Q ≤ (4 / 3 : ℝ) * load (stateAfter I π (cutTime I π Q)) (destAt I π c) + reserve) :
    (bins I π : ℝ) ≤ guardedCost (opt I : ℝ) p (clipped I p π) Y := by
  have hledger := bins_eq I π
  have hp := prefixIncrement_le_max I π Q (4 / 3) (cutTime_le I π Q)
  have hclip : maxPrefix I π Q (4 / 3) - (deficit I - p * (opt I : ℝ)) ≤ clipped I p π :=
    le_max_left _ _
  unfold deficit at hclip
  unfold guardedCost
  by_cases hz : cutTime I π Q = 0
  · have ho : oldCount I π Q = 0 := by
      change (stateAfter I π (cutTime I π Q)).length = 0
      rw [hz]
      rfl
    have hf : prefixPrice I π Q = 0 := by
      unfold prefixPrice
      rw [hz]
      simp [positions]
    have hδ : debit I π Q ≤ 1 / 2 := by
      rcases debit_eq_zero_or_half I π Q with h | h <;> linarith
    have hm := maxPrefix_nonneg I π Q (4 / 3)
    rw [ho, hf, Nat.cast_zero] at hledger
    rw [hzero hz] at hpay
    linarith only [hledger, hδ, hpay, hclip, hm]
  · obtain ⟨c, hc, hsmall, hlow⟩ := cutTime_nonempty I π Q hz
    let s := stateAfter I π (cutTime I π Q)
    let b : Fin s.length := ⟨destAt I π c, by dsimp [s]; rw [← hc]; exact destAt_lt I π c⟩
    have hcount : ((s.length : ℝ) - 1) * (1 - Q) ≤ s.sum - s.get b :=
      old_count_correction I π Q c hc hsmall hlow
    have ha := hcover c hc
    change debit I π Q ≤ (4 / 3 : ℝ) * load s b.val + reserve at ha
    rw [load_eq_get] at ha
    have hfold : prefixIncrement I π Q (4 / 3) (cutTime I π Q) =
        (4 / 3 : ℝ) * s.sum - prefixPrice I π Q := by
      rw [prefixIncrement, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← prefix_volume I π _ (cutTime_le I π Q)]
      rfl
    rw [hfold] at hp
    change ((oldCount I π Q : ℝ) - 1) * (1 - Q) ≤ s.sum - s.get b at hcount
    norm_num at hcount
    change ((oldCount I π Q : ℝ) - 1) * (3 / 4) ≤ s.sum - s.get b at hcount
    linarith only [hledger, hcount, hp, hclip, hpay, ha]

/-- A core arrival to a new bin that reaches three half-units at this step. -/
def NewCompletion (I : Instance) (π : Order I) (j : Fin I.n) : Prop :=
  oldCount I π Q ≤ destAt I π j ∧ Q < I.size (π j) ∧
    binUnits I π Q (destAt I π j) (j.val + 1) = 3

theorem NewCompletion.mem_fullNewIndices {I : Instance} {π : Order I} {j : Fin I.n}
    (h : NewCompletion I π j) : destAt I π j ∈ fullNewIndices I π := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1, dest_lt_final I π j⟩, ?_⟩
  apply le_antisymm (quarter_binUnits_le_three I π _ _ le_rfl)
  have hm := binUnits_mono I π Q (destAt I π j) (Nat.succ_le_of_lt j.isLt)
  rw [h.2.2] at hm
  exact hm

theorem NewCompletion.eq_of_dest_eq {I : Instance} {π : Order I} {j k : Fin I.n}
    (hj : NewCompletion I π j) (hk : NewCompletion I π k)
    (hd : destAt I π j = destAt I π k) : j = k := by
  have impossible (a b : Fin I.n) (ha : NewCompletion I π a) (hb : NewCompletion I π b)
      (he : destAt I π a = destAt I π b) (hlt : a < b) : False := by
    have hle := binUnits_mono I π Q (destAt I π a) (Nat.succ_le_of_lt hlt)
    rw [ha.2.2, he] at hle
    have hnext := hb.2.2
    rw [binUnits_succ, if_pos rfl] at hnext
    have hpos := core_units_pos _ hb.2.1
    omega
  rcases lt_trichotomy j k with h | h | h
  · exact (impossible j k hj hk hd h).elim
  · exact h
  · exact (impossible k j hk hj hd.symm h).elim

theorem new_completion_capacity (I : Instance) (π : Order I) (S : Finset (Fin I.n))
    (hS : ∀ j ∈ S, NewCompletion I π j) : (S.card : ℝ) ≤ fullNew I π := by
  have h := Finset.card_le_card_of_injOn (s := S) (t := fullNewIndices I π) (destAt I π)
    (fun j hj => (hS j hj).mem_fullNewIndices)
    (fun a ha b hb hd => (hS a ha).eq_of_dest_eq (hS b hb) hd)
  unfold fullNew
  exact_mod_cast h

def OldCore (I : Instance) (π : Order I) (j : Fin I.n) : Prop :=
  cutTime I π Q ≤ j.val ∧ destAt I π j < oldCount I π Q ∧ Q < I.size (π j)

/-- Reserve at most one half-price, at the specified physical arrival. -/
def reserveHalf {I : Instance} (r : Option (Fin I.n)) : ℝ := if r.isSome then 1 / 2 else 0

@[simp] theorem reserveHalf_none {I : Instance} : reserveHalf (I := I) none = 0 := rfl

@[simp] theorem reserveHalf_some {I : Instance} (j : Fin I.n) : reserveHalf (some j) = 1 / 2 := rfl

theorem reserveHalf_eq_zero_of_empty_cut {I : Instance} {π : Order I}
    {r : Option (Fin I.n)} (hr : ∀ j, r = some j → OldCore I π j)
    (hzero : cutTime I π Q = 0) : reserveHalf r = 0 := by
  cases r with
  | none => rfl
  | some j =>
    have h := (hr j rfl).2.1
    change destAt I π j < (stateAfter I π (cutTime I π Q)).length at h
    rw [hzero] at h
    exact (Nat.not_lt_zero _ h).elim

def reservedAt {I : Instance} (r : Option (Fin I.n)) (j : Fin I.n) : ℝ :=
  if r = some j then 1 / 2 else 0

def oldAvailable (I : Instance) (π : Order I) (r : Option (Fin I.n)) (j : Fin I.n) : ℝ :=
  price Q (I.size (π j)) - reservedAt r j

/-- The old alternative must actually have half a price left at that step. -/
def Pays (I : Instance) (π : Order I) (r : Option (Fin I.n)) (j : Fin I.n) : Prop :=
  (OldCore I π j ∧ 1 / 2 ≤ oldAvailable I π r j) ∨ NewCompletion I π j

theorem OldCore.pays_of_not_reserved {I : Instance} {π : Order I} {j : Fin I.n}
    (hj : OldCore I π j) {r : Option (Fin I.n)} (hr : r ≠ some j) : Pays I π r j :=
  Or.inl ⟨hj, by simpa [oldAvailable, reservedAt, hr] using half_le_price_of_core Q _ hj.2.2⟩

theorem OldCore.pays_of_large {I : Instance} {π : Order I} {j : Fin I.n}
    (hj : OldCore I π j) (hlarge : 1 / 2 < I.size (π j)) (r : Option (Fin I.n)) : Pays I π r j := by
  by_cases hr : r = some j
  · refine Or.inl ⟨hj, ?_⟩
    norm_num [oldAvailable, reservedAt, hr, price, priceUnits, not_le_of_gt hj.2.2, not_le_of_gt hlarge]
  · exact hj.pays_of_not_reserved hr

theorem old_payment_capacity (I : Instance) (π : Order I) (r : Option (Fin I.n))
    (hr : ∀ j, r = some j → OldCore I π j) (S : Finset (Fin I.n))
    (hS : ∀ j ∈ S, OldCore I π j ∧ 1 / 2 ≤ oldAvailable I π r j) :
    (S.card : ℝ) / 2 ≤ oldReturnPrice I π Q - reserveHalf r := by
  classical
  let A := Finset.univ.filter fun j : Fin I.n => cutTime I π Q ≤ j.val ∧ destAt I π j < oldCount I π Q
  have hm (j : Fin I.n) (h : OldCore I π j) : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
  have hsum : ∑ j ∈ A, reservedAt r j = reserveHalf r := by
    cases r with
    | none => simp [reservedAt, reserveHalf]
    | some k =>
      have hk := hm k (hr k rfl)
      rw [← Finset.sum_erase_add _ _ hk]
      have hz : ∑ j ∈ A.erase k, reservedAt (some k) j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        simp [reservedAt, Ne.symm hne]
      rw [hz]
      simp [reserveHalf, reservedAt]
  have htotal : ∑ j ∈ A, oldAvailable I π r j = oldReturnPrice I π Q - reserveHalf r := by
    simp only [oldAvailable, Finset.sum_sub_distrib, hsum, A, oldReturnPrice]
  rw [← htotal]
  calc
    (S.card : ℝ) / 2 = ∑ _j ∈ S, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ j ∈ S, oldAvailable I π r j := Finset.sum_le_sum fun j hj => (hS j hj).2
    _ ≤ ∑ j ∈ A, oldAvailable I π r j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => hm j (hS j hj).1)
      intro j _ _
      by_cases hj : r = some j
      · exact sub_nonneg.mpr (by simpa [reservedAt, hj] using half_le_price_of_core Q _ (hr j hj).2.2)
      · simpa [oldAvailable, reservedAt, hj] using price_nonneg Q (I.size (π j))

/-- Capacity for distinct paying positions in the original clock. -/
theorem payment_capacity (I : Instance) (π : Order I) (r : Option (Fin I.n))
    (hr : ∀ j, r = some j → OldCore I π j) (S : Finset (Fin I.n))
    (hS : ∀ j ∈ S, Pays I π r j) :
    oldReturnPrice I π Q - reserveHalf r + fullNew I π / 2 ≥ (S.card : ℝ) / 2 := by
  classical
  have hold := old_payment_capacity I π r hr (S.filter (OldCore I π)) (by
    intro j hj
    obtain ⟨hj, ho⟩ := Finset.mem_filter.mp hj
    rcases hS j hj with hp | hn
    · exact hp
    · exact ((not_le_of_gt ho.2.1) hn.1).elim)
  have hnew := new_completion_capacity I π (S.filter fun j => ¬ OldCore I π j) (by
    intro j hj
    obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hj
    exact (hS j hj).resolve_left (fun hp => hn hp.1))
  have hcard := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (OldCore I π)
  have hcard' : ((S.filter (OldCore I π)).card : ℝ) +
      ((S.filter fun j => ¬ OldCore I π j).card : ℝ) = S.card := by exact_mod_cast hcard
  linarith

/-- A subfamily of paid closed intervals with at most one omission. Every
payment is in its own interval, including possibly an endpoint or a gap. -/
theorem payment_capacity_of_closed_intervals {α : Type*} (I : Instance) (π : Order I)
    (r : Option (Fin I.n)) (hr : ∀ j, r = some j → OldCore I π j)
    (paid : Finset α) (Y : ℕ) (hpaid : Y ≤ paid.card + 1) (lo hi : α → ℕ)
    (hdisj : ∀ a ∈ paid, ∀ b ∈ paid, a ≠ b → Disjoint (Finset.Icc (lo a) (hi a)) (Finset.Icc (lo b) (hi b)))
    (hslot : ∀ a ∈ paid, ∃ j : Fin I.n, lo a ≤ j.val ∧ j.val ≤ hi a ∧ Pays I π r j) :
    oldReturnPrice I π Q - reserveHalf r + fullNew I π / 2 ≥ ((Y : ℝ) - 1) / 2 := by
  classical
  let pay (a : α) : Fin I.n := if ha : a ∈ paid then (hslot a ha).choose else ⟨0, I.n_pos⟩
  have hp (a : α) (ha : a ∈ paid) : lo a ≤ (pay a).val ∧ (pay a).val ≤ hi a ∧ Pays I π r (pay a) := by
    simpa only [pay, dif_pos ha] using (hslot a ha).choose_spec
  have hinj : Set.InjOn pay ↑paid := by
    intro a ha b hb he
    change a ∈ paid at ha
    change b ∈ paid at hb
    by_contra hne
    have hm : (pay a).val ∈ Finset.Icc (lo b) (hi b) := by
      rw [he]
      exact Finset.mem_Icc.mpr ⟨(hp b hb).1, (hp b hb).2.1⟩
    exact Finset.disjoint_left.mp (hdisj a ha b hb hne)
      (Finset.mem_Icc.mpr ⟨(hp a ha).1, (hp a ha).2.1⟩) hm
  have h := payment_capacity I π r hr (paid.image pay) (by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact (hp a ha).2.2)
  rw [Finset.card_image_of_injOn hinj] at h
  have hpaid' : (Y : ℝ) ≤ (paid.card : ℝ) + 1 := by exact_mod_cast hpaid
  linarith

end

end BFAbsolute.Tail.GuardLedger
