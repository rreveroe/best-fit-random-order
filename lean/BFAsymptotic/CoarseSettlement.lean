import BFAsymptotic.BellmanPotential

namespace BFAsymptotic.Bellman

/-- Find the smallest archived lower entry among exact coarse inventory
matches. Lookup order and any duplicate row are harmless. -/
def matchingLow (D : Data) (u : List CoarseAtom) : List ℕ → Option ℚ
  | [] => none
  | i::is =>
    let tail := matchingLow D u is
    if List.Perm u (D.row i).stock then
      some (match tail with | none => (D.row i).lower | some v => min (D.row i).lower v)
    else tail

private theorem matchingLow_congr (D : Data) {u v : List CoarseAtom} (h : List.Perm u v) (is : List ℕ) :
    matchingLow D u is = matchingLow D v is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have he : List.Perm u (D.row i).stock ↔ List.Perm v (D.row i).stock :=
      ⟨fun hu => h.symm.trans hu,fun hv => h.trans hv⟩
    by_cases hi : List.Perm u (D.row i).stock
    · simp only [matchingLow,if_pos hi,if_pos (he.mp hi),ih]
    · simp only [matchingLow,if_neg hi,if_neg (fun hv => hi (he.mpr hv)),ih]

theorem matchingLow_le (D : Data) (u : List CoarseAtom) (is : List ℕ) (i : ℕ)
    (hi : i ∈ is) (hs : List.Perm u (D.row i).stock) :
    ∃ L, matchingLow D u is = some L ∧ L ≤ (D.row i).lower := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rcases List.mem_cons.mp hi with rfl | ht
    · rw [matchingLow,if_pos hs]
      cases h : matchingLow D u is with
      | none => exact ⟨_,rfl,le_rfl⟩
      | some v => exact ⟨_,rfl,min_le_left _ _⟩
    · obtain ⟨L,hL,hle⟩ := ih ht
      by_cases hj : List.Perm u (D.row j).stock
      · rw [matchingLow,if_pos hj,hL]
        exact ⟨_,rfl,(min_le_right _ _).trans hle⟩
      · rw [matchingLow,if_neg hj,hL]
        exact ⟨_,rfl,hle⟩

/-- On an unmatched stock the cutoff pays only the separately certified
linear high-inventory lower bound. At or above saturation it may always
use that bound; the target cutoff has at most four outer records. -/
def settleList (D : Data) (u : List CoarseAtom) : ℚ :=
  let high := highLower - rate*(23/3)*inventory u
  if u.count .mixed < capM then (matchingLow D u (List.range D.length)).getD high else high

theorem settleList_perm (D : Data) {u v : List CoarseAtom} (h : List.Perm u v) : settleList D u = settleList D v := by
  have hi : inventory u = inventory v := (h.map inventoryUnit).sum_eq
  unfold settleList
  rw [hi,h.count_eq, matchingLow_congr D h]

def settlement (D : Data) (u : EnvelopeStock) : ℚ := Quot.lift (settleList D) (fun _ _ h => settleList_perm D h) u

@[simp] theorem settlement_coe (D : Data) (u : List CoarseAtom) : settlement D (u : EnvelopeStock) = settleList D u := rfl

private theorem mixed_count_extra (k : ℕ) (u : EnvelopeStock) : (addMixed k u).count mAtom = u.count mAtom + k := by
  induction k with
  | zero => simp [addMixed]
  | succ k ih => change (mAtom ::ₘ addMixed k u).count mAtom = _; rw [Multiset.count_cons_self,ih]; omega

/-- The fixed rational settlement used at every interpolation node is
pessimistic relative to the actual Bellman lower potential at 256 tiers. -/
theorem settlement_le_L {D : Data} (s : State D) : (settlement D (s.physical.view : EnvelopeStock) : ℝ) ≤ s.L := by
  let u := s.physical.view
  by_cases hc : u.count mAtom < capM
  · have hx : s.excess = 0 := s.over.resolve_right fun hs => by
      have he := congrArg (Multiset.count mAtom) s.bag
      rw [mixed_count_extra,Multiset.coe_count,Multiset.coe_count] at he
      change u.count mAtom = (D.row s.index).stock.count mAtom+s.excess at he
      unfold sat at hs
      change (D.row s.index).stock.count mAtom = 8 at hs
      change u.count mAtom < 8 at hc
      omega
    have he := s.bag
    rw [hx] at he
    have hp : List.Perm u (D.row s.index).stock := Multiset.coe_eq_coe.mp he
    obtain ⟨L,hL,hb⟩ := matchingLow_le D u (List.range D.length) s.index (List.mem_range.mpr s.bounded) hp
    have hL' : settleList D u = L := by simp [settleList,hc,hL]
    change (settleList D u : ℝ) ≤ s.L
    rw [hL',State.L,if_pos hx]
    exact (show (L : ℝ) ≤ ((D.row s.index).lower : ℝ) from by exact_mod_cast hb).trans (le_max_left _ _)
  · change (settleList D u : ℝ) ≤ s.L
    have he : (settleList D u : ℝ) = s.highL := by
      unfold settleList State.highL
      rw [if_neg hc]
      push_cast
      norm_num [u]
    rw [he]
    exact s.high_le_L

/-- A compact additive key for low lookup. Soundness only needs the
permutation invariance and the verified row inequalities, not injectivity
of this arithmetic key on arbitrary multisets. -/
def coarseCode : CoarseAtom → ℕ
  | .mixed => 0
  | .outerPair => 1
  | .single (.inner j) => 2+j.val
  | .single .outerSmall => 6
  | .single .outerLarge => 7
  | .triple z => 8+(z+2).toNat % 9
  | .innerPair a b => 17+9*((a+2).toNat % 9)+((b+2).toNat % 9)

def fingerprint (s : List CoarseAtom) : ℕ := (s.map (fun b => 16^(coarseCode b))).sum

def fastSettleList (lookup : ℕ → ℚ) (u : List CoarseAtom) : ℚ :=
  if u.count .mixed < capM then lookup (fingerprint u) else highLower-rate*(23/3)*inventory u

theorem fastSettleList_perm (lookup : ℕ → ℚ) {u v : List CoarseAtom} (h : List.Perm u v) :
    fastSettleList lookup u = fastSettleList lookup v := by
  have hi : inventory u = inventory v := (h.map inventoryUnit).sum_eq
  have hf : fingerprint u = fingerprint v := (h.map _).sum_eq
  unfold fastSettleList
  rw [hi,hf,h.count_eq]

def fastSettlement (lookup : ℕ → ℚ) (s : EnvelopeStock) : ℚ :=
  Quot.lift (fastSettleList lookup) (fun _ _ h => fastSettleList_perm lookup h) s

/-- The finite lookup certificate pays only a value already allowed by
that row. Thus a collision cannot lead to an optimistic settlement. -/
theorem fast_settlement_le_L {D : Data} (lookup : ℕ → ℚ)
    (cert : ∀ i < D.length, lookup (fingerprint (D.row i).stock) ≤ (D.row i).lower) (s : State D) :
    (fastSettlement lookup (s.physical.view : EnvelopeStock) : ℝ) ≤ s.L := by
  let u := s.physical.view
  change (fastSettleList lookup u : ℝ) ≤ s.L
  by_cases hc : u.count .mixed < capM
  · have hx : s.excess = 0 := s.over.resolve_right fun hs => by
      have he := congrArg (Multiset.count mAtom) s.bag
      rw [mixed_count_extra,Multiset.coe_count,Multiset.coe_count] at he
      have hs' : (D.row s.index).stock.count mAtom = 8 := hs
      have hc' : u.count mAtom < 8 := hc
      change u.count mAtom = _ at he
      omega
    have he := s.bag
    rw [hx] at he
    have hp : List.Perm u (D.row s.index).stock := Multiset.coe_eq_coe.mp he
    have hf : fingerprint u = fingerprint (D.row s.index).stock := (hp.map _).sum_eq
    rw [fastSettleList,if_pos hc,hf,State.L,if_pos hx]
    exact (show _ ≤ ((D.row s.index).lower : ℝ) from by exact_mod_cast cert s.index s.bounded).trans (le_max_left _ _)
  · have he : (fastSettleList lookup u : ℝ) = s.highL := by
      unfold fastSettleList State.highL
      rw [if_neg hc]
      push_cast
      norm_num [u]
    rw [he]
    exact s.high_le_L

end BFAsymptotic.Bellman
