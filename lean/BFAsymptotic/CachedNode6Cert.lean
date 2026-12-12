import BFAsymptotic.CachedNode6Shards.S000
import BFAsymptotic.CachedNode6Shards.S001
import BFAsymptotic.CachedNode6Shards.S002
import BFAsymptotic.CachedNode6Shards.S003
import BFAsymptotic.CachedNode6Shards.S004
import BFAsymptotic.CachedNode6Shards.S005
import BFAsymptotic.CachedNode6Shards.S006
import BFAsymptotic.CachedNode6Shards.S007
import BFAsymptotic.CachedNode6Shards.S008
import BFAsymptotic.CachedNode6Shards.S009
import BFAsymptotic.CachedNode6Shards.S010
import BFAsymptotic.CachedNode6Shards.S011
import BFAsymptotic.CachedNode6Shards.S012
import BFAsymptotic.CachedNode6Shards.S013
import BFAsymptotic.CachedNode6Shards.S014
import BFAsymptotic.CachedNode6Shards.S015
import BFAsymptotic.CachedNode6Shards.S016
import BFAsymptotic.CachedNode6Shards.S017
import BFAsymptotic.CachedNode6Shards.S018
import BFAsymptotic.CachedNode6Shards.S019
import BFAsymptotic.CachedNode6Shards.S020
import BFAsymptotic.CachedNode6Shards.S021
import BFAsymptotic.CachedNode6Shards.S022
import BFAsymptotic.CachedNode6Shards.S023
import BFAsymptotic.CachedNode6Shards.S024
import BFAsymptotic.CachedNode6Shards.S025
import BFAsymptotic.CachedNode6Shards.S026
import BFAsymptotic.CachedNode6Shards.S027
import BFAsymptotic.CachedNode6Shards.S028
import BFAsymptotic.CachedNode6Shards.S029
import BFAsymptotic.CachedNode6Shards.S030
import BFAsymptotic.CachedNode6Shards.S031
import BFAsymptotic.CachedNode6Shards.S032
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.CachedNode6
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000


private theorem checkedRange_0_2 (b : ℕ) (hl : 0 ≤ b) (hh : b < 16) : b < 264 → block b = true := by
  by_cases hm : b < 8
  · exact checked_S000 b hl (by omega)
  · exact checked_S001 b (by omega) hh

private theorem checkedRange_2_4 (b : ℕ) (hl : 16 ≤ b) (hh : b < 32) : b < 264 → block b = true := by
  by_cases hm : b < 24
  · exact checked_S002 b hl (by omega)
  · exact checked_S003 b (by omega) hh

private theorem checkedRange_0_4 (b : ℕ) (hl : 0 ≤ b) (hh : b < 32) : b < 264 → block b = true := by
  by_cases hm : b < 16
  · exact checkedRange_0_2 b hl (by omega)
  · exact checkedRange_2_4 b (by omega) hh

private theorem checkedRange_4_6 (b : ℕ) (hl : 32 ≤ b) (hh : b < 48) : b < 264 → block b = true := by
  by_cases hm : b < 40
  · exact checked_S004 b hl (by omega)
  · exact checked_S005 b (by omega) hh

private theorem checkedRange_6_8 (b : ℕ) (hl : 48 ≤ b) (hh : b < 64) : b < 264 → block b = true := by
  by_cases hm : b < 56
  · exact checked_S006 b hl (by omega)
  · exact checked_S007 b (by omega) hh

private theorem checkedRange_4_8 (b : ℕ) (hl : 32 ≤ b) (hh : b < 64) : b < 264 → block b = true := by
  by_cases hm : b < 48
  · exact checkedRange_4_6 b hl (by omega)
  · exact checkedRange_6_8 b (by omega) hh

private theorem checkedRange_0_8 (b : ℕ) (hl : 0 ≤ b) (hh : b < 64) : b < 264 → block b = true := by
  by_cases hm : b < 32
  · exact checkedRange_0_4 b hl (by omega)
  · exact checkedRange_4_8 b (by omega) hh

private theorem checkedRange_8_10 (b : ℕ) (hl : 64 ≤ b) (hh : b < 80) : b < 264 → block b = true := by
  by_cases hm : b < 72
  · exact checked_S008 b hl (by omega)
  · exact checked_S009 b (by omega) hh

private theorem checkedRange_10_12 (b : ℕ) (hl : 80 ≤ b) (hh : b < 96) : b < 264 → block b = true := by
  by_cases hm : b < 88
  · exact checked_S010 b hl (by omega)
  · exact checked_S011 b (by omega) hh

private theorem checkedRange_8_12 (b : ℕ) (hl : 64 ≤ b) (hh : b < 96) : b < 264 → block b = true := by
  by_cases hm : b < 80
  · exact checkedRange_8_10 b hl (by omega)
  · exact checkedRange_10_12 b (by omega) hh

private theorem checkedRange_12_14 (b : ℕ) (hl : 96 ≤ b) (hh : b < 112) : b < 264 → block b = true := by
  by_cases hm : b < 104
  · exact checked_S012 b hl (by omega)
  · exact checked_S013 b (by omega) hh

private theorem checkedRange_14_16 (b : ℕ) (hl : 112 ≤ b) (hh : b < 128) : b < 264 → block b = true := by
  by_cases hm : b < 120
  · exact checked_S014 b hl (by omega)
  · exact checked_S015 b (by omega) hh

private theorem checkedRange_12_16 (b : ℕ) (hl : 96 ≤ b) (hh : b < 128) : b < 264 → block b = true := by
  by_cases hm : b < 112
  · exact checkedRange_12_14 b hl (by omega)
  · exact checkedRange_14_16 b (by omega) hh

private theorem checkedRange_8_16 (b : ℕ) (hl : 64 ≤ b) (hh : b < 128) : b < 264 → block b = true := by
  by_cases hm : b < 96
  · exact checkedRange_8_12 b hl (by omega)
  · exact checkedRange_12_16 b (by omega) hh

private theorem checkedRange_0_16 (b : ℕ) (hl : 0 ≤ b) (hh : b < 128) : b < 264 → block b = true := by
  by_cases hm : b < 64
  · exact checkedRange_0_8 b hl (by omega)
  · exact checkedRange_8_16 b (by omega) hh

private theorem checkedRange_16_18 (b : ℕ) (hl : 128 ≤ b) (hh : b < 144) : b < 264 → block b = true := by
  by_cases hm : b < 136
  · exact checked_S016 b hl (by omega)
  · exact checked_S017 b (by omega) hh

private theorem checkedRange_18_20 (b : ℕ) (hl : 144 ≤ b) (hh : b < 160) : b < 264 → block b = true := by
  by_cases hm : b < 152
  · exact checked_S018 b hl (by omega)
  · exact checked_S019 b (by omega) hh

private theorem checkedRange_16_20 (b : ℕ) (hl : 128 ≤ b) (hh : b < 160) : b < 264 → block b = true := by
  by_cases hm : b < 144
  · exact checkedRange_16_18 b hl (by omega)
  · exact checkedRange_18_20 b (by omega) hh

private theorem checkedRange_20_22 (b : ℕ) (hl : 160 ≤ b) (hh : b < 176) : b < 264 → block b = true := by
  by_cases hm : b < 168
  · exact checked_S020 b hl (by omega)
  · exact checked_S021 b (by omega) hh

private theorem checkedRange_22_24 (b : ℕ) (hl : 176 ≤ b) (hh : b < 192) : b < 264 → block b = true := by
  by_cases hm : b < 184
  · exact checked_S022 b hl (by omega)
  · exact checked_S023 b (by omega) hh

private theorem checkedRange_20_24 (b : ℕ) (hl : 160 ≤ b) (hh : b < 192) : b < 264 → block b = true := by
  by_cases hm : b < 176
  · exact checkedRange_20_22 b hl (by omega)
  · exact checkedRange_22_24 b (by omega) hh

private theorem checkedRange_16_24 (b : ℕ) (hl : 128 ≤ b) (hh : b < 192) : b < 264 → block b = true := by
  by_cases hm : b < 160
  · exact checkedRange_16_20 b hl (by omega)
  · exact checkedRange_20_24 b (by omega) hh

private theorem checkedRange_24_26 (b : ℕ) (hl : 192 ≤ b) (hh : b < 208) : b < 264 → block b = true := by
  by_cases hm : b < 200
  · exact checked_S024 b hl (by omega)
  · exact checked_S025 b (by omega) hh

private theorem checkedRange_26_28 (b : ℕ) (hl : 208 ≤ b) (hh : b < 224) : b < 264 → block b = true := by
  by_cases hm : b < 216
  · exact checked_S026 b hl (by omega)
  · exact checked_S027 b (by omega) hh

private theorem checkedRange_24_28 (b : ℕ) (hl : 192 ≤ b) (hh : b < 224) : b < 264 → block b = true := by
  by_cases hm : b < 208
  · exact checkedRange_24_26 b hl (by omega)
  · exact checkedRange_26_28 b (by omega) hh

private theorem checkedRange_28_30 (b : ℕ) (hl : 224 ≤ b) (hh : b < 240) : b < 264 → block b = true := by
  by_cases hm : b < 232
  · exact checked_S028 b hl (by omega)
  · exact checked_S029 b (by omega) hh

private theorem checkedRange_31_33 (b : ℕ) (hl : 248 ≤ b) (hh : b < 264) : b < 264 → block b = true := by
  by_cases hm : b < 256
  · exact checked_S031 b hl (by omega)
  · exact checked_S032 b (by omega) hh

private theorem checkedRange_30_33 (b : ℕ) (hl : 240 ≤ b) (hh : b < 264) : b < 264 → block b = true := by
  by_cases hm : b < 248
  · exact checked_S030 b hl (by omega)
  · exact checkedRange_31_33 b (by omega) hh

private theorem checkedRange_28_33 (b : ℕ) (hl : 224 ≤ b) (hh : b < 264) : b < 264 → block b = true := by
  by_cases hm : b < 240
  · exact checkedRange_28_30 b hl (by omega)
  · exact checkedRange_30_33 b (by omega) hh

private theorem checkedRange_24_33 (b : ℕ) (hl : 192 ≤ b) (hh : b < 264) : b < 264 → block b = true := by
  by_cases hm : b < 224
  · exact checkedRange_24_28 b hl (by omega)
  · exact checkedRange_28_33 b (by omega) hh

private theorem checkedRange_16_33 (b : ℕ) (hl : 128 ≤ b) (hh : b < 264) : b < 264 → block b = true := by
  by_cases hm : b < 192
  · exact checkedRange_16_24 b hl (by omega)
  · exact checkedRange_24_33 b (by omega) hh

private theorem checkedRange_0_33 (b : ℕ) (hl : 0 ≤ b) (hh : b < 264) : b < 264 → block b = true := by
  by_cases hm : b < 128
  · exact checkedRange_0_16 b hl (by omega)
  · exact checkedRange_16_33 b (by omega) hh

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 264 := by have := i.isLt; change i.val < 3684 at this; omega
  have h := checkedRange_0_33 (i.val/14) (Nat.zero_le _) (by omega) hi
  exact local_block_sound rootOK ((i.val/14)*14) 14 h i (by omega)

private theorem edgeMass : (∑ a, codeMass 6 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 6 a) = 23*6 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 16).all (fun a => decide (codeMass 6 a = (codeWeights 6 a : ℚ)/(23*6 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 5
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*6 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*6 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 6 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 6 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel)
    (fun j => row_cached_sound archivedBoundaryCache archived_boundary_cache_valid hint (numRows-1) 6 row 22 j (checked j)), endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.CachedNode6
