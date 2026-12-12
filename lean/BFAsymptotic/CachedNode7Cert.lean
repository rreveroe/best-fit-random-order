import BFAsymptotic.CachedNode7Shards.S000
import BFAsymptotic.CachedNode7Shards.S001
import BFAsymptotic.CachedNode7Shards.S002
import BFAsymptotic.CachedNode7Shards.S003
import BFAsymptotic.CachedNode7Shards.S004
import BFAsymptotic.CachedNode7Shards.S005
import BFAsymptotic.CachedNode7Shards.S006
import BFAsymptotic.CachedNode7Shards.S007
import BFAsymptotic.CachedNode7Shards.S008
import BFAsymptotic.CachedNode7Shards.S009
import BFAsymptotic.CachedNode7Shards.S010
import BFAsymptotic.CachedNode7Shards.S011
import BFAsymptotic.CachedNode7Shards.S012
import BFAsymptotic.CachedNode7Shards.S013
import BFAsymptotic.CachedNode7Shards.S014
import BFAsymptotic.CachedNode7Shards.S015
import BFAsymptotic.CachedNode7Shards.S016
import BFAsymptotic.CachedNode7Shards.S017
import BFAsymptotic.CachedNode7Shards.S018
import BFAsymptotic.CachedNode7Shards.S019
import BFAsymptotic.CachedNode7Shards.S020
import BFAsymptotic.CachedNode7Shards.S021
import BFAsymptotic.CachedNode7Shards.S022
import BFAsymptotic.CachedNode7Shards.S023
import BFAsymptotic.CachedNode7Shards.S024
import BFAsymptotic.CachedNode7Shards.S025
import BFAsymptotic.CachedNode7Shards.S026
import BFAsymptotic.CachedNode7Shards.S027
import BFAsymptotic.CachedNode7Shards.S028
import BFAsymptotic.CachedNode7Shards.S029
import BFAsymptotic.CachedNode7Shards.S030
import BFAsymptotic.CachedNode7Shards.S031
import BFAsymptotic.CachedNode7Shards.S032
import BFAsymptotic.CachedNode7Shards.S033
import BFAsymptotic.CachedNode7Shards.S034
import BFAsymptotic.CachedNode7Shards.S035
import BFAsymptotic.CachedNode7Shards.S036
import BFAsymptotic.CachedNode7Shards.S037
import BFAsymptotic.CachedNode7Shards.S038
import BFAsymptotic.CachedNode7Shards.S039
import BFAsymptotic.CachedNode7Shards.S040
import BFAsymptotic.CachedNode7Shards.S041
import BFAsymptotic.CachedNode7Shards.S042
import BFAsymptotic.CachedNode7Shards.S043
import BFAsymptotic.CachedNode7Shards.S044
import BFAsymptotic.CachedNode7Shards.S045
import BFAsymptotic.CachedNode7Shards.S046
import BFAsymptotic.CachedNode7Shards.S047
import BFAsymptotic.CachedNode7Shards.S048
import BFAsymptotic.CachedNode7Shards.S049
import BFAsymptotic.CachedNode7Shards.S050
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.CachedNode7
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000


private theorem checkedRange_1_3 (b : ℕ) (hl : 8 ≤ b) (hh : b < 24) : b < 404 → block b = true := by
  by_cases hm : b < 16
  · exact checked_S001 b hl (by omega)
  · exact checked_S002 b (by omega) hh

private theorem checkedRange_0_3 (b : ℕ) (hl : 0 ≤ b) (hh : b < 24) : b < 404 → block b = true := by
  by_cases hm : b < 8
  · exact checked_S000 b hl (by omega)
  · exact checkedRange_1_3 b (by omega) hh

private theorem checkedRange_4_6 (b : ℕ) (hl : 32 ≤ b) (hh : b < 48) : b < 404 → block b = true := by
  by_cases hm : b < 40
  · exact checked_S004 b hl (by omega)
  · exact checked_S005 b (by omega) hh

private theorem checkedRange_3_6 (b : ℕ) (hl : 24 ≤ b) (hh : b < 48) : b < 404 → block b = true := by
  by_cases hm : b < 32
  · exact checked_S003 b hl (by omega)
  · exact checkedRange_4_6 b (by omega) hh

private theorem checkedRange_0_6 (b : ℕ) (hl : 0 ≤ b) (hh : b < 48) : b < 404 → block b = true := by
  by_cases hm : b < 24
  · exact checkedRange_0_3 b hl (by omega)
  · exact checkedRange_3_6 b (by omega) hh

private theorem checkedRange_7_9 (b : ℕ) (hl : 56 ≤ b) (hh : b < 72) : b < 404 → block b = true := by
  by_cases hm : b < 64
  · exact checked_S007 b hl (by omega)
  · exact checked_S008 b (by omega) hh

private theorem checkedRange_6_9 (b : ℕ) (hl : 48 ≤ b) (hh : b < 72) : b < 404 → block b = true := by
  by_cases hm : b < 56
  · exact checked_S006 b hl (by omega)
  · exact checkedRange_7_9 b (by omega) hh

private theorem checkedRange_10_12 (b : ℕ) (hl : 80 ≤ b) (hh : b < 96) : b < 404 → block b = true := by
  by_cases hm : b < 88
  · exact checked_S010 b hl (by omega)
  · exact checked_S011 b (by omega) hh

private theorem checkedRange_9_12 (b : ℕ) (hl : 72 ≤ b) (hh : b < 96) : b < 404 → block b = true := by
  by_cases hm : b < 80
  · exact checked_S009 b hl (by omega)
  · exact checkedRange_10_12 b (by omega) hh

private theorem checkedRange_6_12 (b : ℕ) (hl : 48 ≤ b) (hh : b < 96) : b < 404 → block b = true := by
  by_cases hm : b < 72
  · exact checkedRange_6_9 b hl (by omega)
  · exact checkedRange_9_12 b (by omega) hh

private theorem checkedRange_0_12 (b : ℕ) (hl : 0 ≤ b) (hh : b < 96) : b < 404 → block b = true := by
  by_cases hm : b < 48
  · exact checkedRange_0_6 b hl (by omega)
  · exact checkedRange_6_12 b (by omega) hh

private theorem checkedRange_13_15 (b : ℕ) (hl : 104 ≤ b) (hh : b < 120) : b < 404 → block b = true := by
  by_cases hm : b < 112
  · exact checked_S013 b hl (by omega)
  · exact checked_S014 b (by omega) hh

private theorem checkedRange_12_15 (b : ℕ) (hl : 96 ≤ b) (hh : b < 120) : b < 404 → block b = true := by
  by_cases hm : b < 104
  · exact checked_S012 b hl (by omega)
  · exact checkedRange_13_15 b (by omega) hh

private theorem checkedRange_16_18 (b : ℕ) (hl : 128 ≤ b) (hh : b < 144) : b < 404 → block b = true := by
  by_cases hm : b < 136
  · exact checked_S016 b hl (by omega)
  · exact checked_S017 b (by omega) hh

private theorem checkedRange_15_18 (b : ℕ) (hl : 120 ≤ b) (hh : b < 144) : b < 404 → block b = true := by
  by_cases hm : b < 128
  · exact checked_S015 b hl (by omega)
  · exact checkedRange_16_18 b (by omega) hh

private theorem checkedRange_12_18 (b : ℕ) (hl : 96 ≤ b) (hh : b < 144) : b < 404 → block b = true := by
  by_cases hm : b < 120
  · exact checkedRange_12_15 b hl (by omega)
  · exact checkedRange_15_18 b (by omega) hh

private theorem checkedRange_19_21 (b : ℕ) (hl : 152 ≤ b) (hh : b < 168) : b < 404 → block b = true := by
  by_cases hm : b < 160
  · exact checked_S019 b hl (by omega)
  · exact checked_S020 b (by omega) hh

private theorem checkedRange_18_21 (b : ℕ) (hl : 144 ≤ b) (hh : b < 168) : b < 404 → block b = true := by
  by_cases hm : b < 152
  · exact checked_S018 b hl (by omega)
  · exact checkedRange_19_21 b (by omega) hh

private theorem checkedRange_21_23 (b : ℕ) (hl : 168 ≤ b) (hh : b < 184) : b < 404 → block b = true := by
  by_cases hm : b < 176
  · exact checked_S021 b hl (by omega)
  · exact checked_S022 b (by omega) hh

private theorem checkedRange_23_25 (b : ℕ) (hl : 184 ≤ b) (hh : b < 200) : b < 404 → block b = true := by
  by_cases hm : b < 192
  · exact checked_S023 b hl (by omega)
  · exact checked_S024 b (by omega) hh

private theorem checkedRange_21_25 (b : ℕ) (hl : 168 ≤ b) (hh : b < 200) : b < 404 → block b = true := by
  by_cases hm : b < 184
  · exact checkedRange_21_23 b hl (by omega)
  · exact checkedRange_23_25 b (by omega) hh

private theorem checkedRange_18_25 (b : ℕ) (hl : 144 ≤ b) (hh : b < 200) : b < 404 → block b = true := by
  by_cases hm : b < 168
  · exact checkedRange_18_21 b hl (by omega)
  · exact checkedRange_21_25 b (by omega) hh

private theorem checkedRange_12_25 (b : ℕ) (hl : 96 ≤ b) (hh : b < 200) : b < 404 → block b = true := by
  by_cases hm : b < 144
  · exact checkedRange_12_18 b hl (by omega)
  · exact checkedRange_18_25 b (by omega) hh

private theorem checkedRange_0_25 (b : ℕ) (hl : 0 ≤ b) (hh : b < 200) : b < 404 → block b = true := by
  by_cases hm : b < 96
  · exact checkedRange_0_12 b hl (by omega)
  · exact checkedRange_12_25 b (by omega) hh

private theorem checkedRange_26_28 (b : ℕ) (hl : 208 ≤ b) (hh : b < 224) : b < 404 → block b = true := by
  by_cases hm : b < 216
  · exact checked_S026 b hl (by omega)
  · exact checked_S027 b (by omega) hh

private theorem checkedRange_25_28 (b : ℕ) (hl : 200 ≤ b) (hh : b < 224) : b < 404 → block b = true := by
  by_cases hm : b < 208
  · exact checked_S025 b hl (by omega)
  · exact checkedRange_26_28 b (by omega) hh

private theorem checkedRange_29_31 (b : ℕ) (hl : 232 ≤ b) (hh : b < 248) : b < 404 → block b = true := by
  by_cases hm : b < 240
  · exact checked_S029 b hl (by omega)
  · exact checked_S030 b (by omega) hh

private theorem checkedRange_28_31 (b : ℕ) (hl : 224 ≤ b) (hh : b < 248) : b < 404 → block b = true := by
  by_cases hm : b < 232
  · exact checked_S028 b hl (by omega)
  · exact checkedRange_29_31 b (by omega) hh

private theorem checkedRange_25_31 (b : ℕ) (hl : 200 ≤ b) (hh : b < 248) : b < 404 → block b = true := by
  by_cases hm : b < 224
  · exact checkedRange_25_28 b hl (by omega)
  · exact checkedRange_28_31 b (by omega) hh

private theorem checkedRange_32_34 (b : ℕ) (hl : 256 ≤ b) (hh : b < 272) : b < 404 → block b = true := by
  by_cases hm : b < 264
  · exact checked_S032 b hl (by omega)
  · exact checked_S033 b (by omega) hh

private theorem checkedRange_31_34 (b : ℕ) (hl : 248 ≤ b) (hh : b < 272) : b < 404 → block b = true := by
  by_cases hm : b < 256
  · exact checked_S031 b hl (by omega)
  · exact checkedRange_32_34 b (by omega) hh

private theorem checkedRange_34_36 (b : ℕ) (hl : 272 ≤ b) (hh : b < 288) : b < 404 → block b = true := by
  by_cases hm : b < 280
  · exact checked_S034 b hl (by omega)
  · exact checked_S035 b (by omega) hh

private theorem checkedRange_36_38 (b : ℕ) (hl : 288 ≤ b) (hh : b < 304) : b < 404 → block b = true := by
  by_cases hm : b < 296
  · exact checked_S036 b hl (by omega)
  · exact checked_S037 b (by omega) hh

private theorem checkedRange_34_38 (b : ℕ) (hl : 272 ≤ b) (hh : b < 304) : b < 404 → block b = true := by
  by_cases hm : b < 288
  · exact checkedRange_34_36 b hl (by omega)
  · exact checkedRange_36_38 b (by omega) hh

private theorem checkedRange_31_38 (b : ℕ) (hl : 248 ≤ b) (hh : b < 304) : b < 404 → block b = true := by
  by_cases hm : b < 272
  · exact checkedRange_31_34 b hl (by omega)
  · exact checkedRange_34_38 b (by omega) hh

private theorem checkedRange_25_38 (b : ℕ) (hl : 200 ≤ b) (hh : b < 304) : b < 404 → block b = true := by
  by_cases hm : b < 248
  · exact checkedRange_25_31 b hl (by omega)
  · exact checkedRange_31_38 b (by omega) hh

private theorem checkedRange_39_41 (b : ℕ) (hl : 312 ≤ b) (hh : b < 328) : b < 404 → block b = true := by
  by_cases hm : b < 320
  · exact checked_S039 b hl (by omega)
  · exact checked_S040 b (by omega) hh

private theorem checkedRange_38_41 (b : ℕ) (hl : 304 ≤ b) (hh : b < 328) : b < 404 → block b = true := by
  by_cases hm : b < 312
  · exact checked_S038 b hl (by omega)
  · exact checkedRange_39_41 b (by omega) hh

private theorem checkedRange_42_44 (b : ℕ) (hl : 336 ≤ b) (hh : b < 352) : b < 404 → block b = true := by
  by_cases hm : b < 344
  · exact checked_S042 b hl (by omega)
  · exact checked_S043 b (by omega) hh

private theorem checkedRange_41_44 (b : ℕ) (hl : 328 ≤ b) (hh : b < 352) : b < 404 → block b = true := by
  by_cases hm : b < 336
  · exact checked_S041 b hl (by omega)
  · exact checkedRange_42_44 b (by omega) hh

private theorem checkedRange_38_44 (b : ℕ) (hl : 304 ≤ b) (hh : b < 352) : b < 404 → block b = true := by
  by_cases hm : b < 328
  · exact checkedRange_38_41 b hl (by omega)
  · exact checkedRange_41_44 b (by omega) hh

private theorem checkedRange_45_47 (b : ℕ) (hl : 360 ≤ b) (hh : b < 376) : b < 404 → block b = true := by
  by_cases hm : b < 368
  · exact checked_S045 b hl (by omega)
  · exact checked_S046 b (by omega) hh

private theorem checkedRange_44_47 (b : ℕ) (hl : 352 ≤ b) (hh : b < 376) : b < 404 → block b = true := by
  by_cases hm : b < 360
  · exact checked_S044 b hl (by omega)
  · exact checkedRange_45_47 b (by omega) hh

private theorem checkedRange_47_49 (b : ℕ) (hl : 376 ≤ b) (hh : b < 392) : b < 404 → block b = true := by
  by_cases hm : b < 384
  · exact checked_S047 b hl (by omega)
  · exact checked_S048 b (by omega) hh

private theorem checkedRange_49_51 (b : ℕ) (hl : 392 ≤ b) (hh : b < 408) : b < 404 → block b = true := by
  by_cases hm : b < 400
  · exact checked_S049 b hl (by omega)
  · exact checked_S050 b (by omega) hh

private theorem checkedRange_47_51 (b : ℕ) (hl : 376 ≤ b) (hh : b < 408) : b < 404 → block b = true := by
  by_cases hm : b < 392
  · exact checkedRange_47_49 b hl (by omega)
  · exact checkedRange_49_51 b (by omega) hh

private theorem checkedRange_44_51 (b : ℕ) (hl : 352 ≤ b) (hh : b < 408) : b < 404 → block b = true := by
  by_cases hm : b < 376
  · exact checkedRange_44_47 b hl (by omega)
  · exact checkedRange_47_51 b (by omega) hh

private theorem checkedRange_38_51 (b : ℕ) (hl : 304 ≤ b) (hh : b < 408) : b < 404 → block b = true := by
  by_cases hm : b < 352
  · exact checkedRange_38_44 b hl (by omega)
  · exact checkedRange_44_51 b (by omega) hh

private theorem checkedRange_25_51 (b : ℕ) (hl : 200 ≤ b) (hh : b < 408) : b < 404 → block b = true := by
  by_cases hm : b < 304
  · exact checkedRange_25_38 b hl (by omega)
  · exact checkedRange_38_51 b (by omega) hh

private theorem checkedRange_0_51 (b : ℕ) (hl : 0 ≤ b) (hh : b < 408) : b < 404 → block b = true := by
  by_cases hm : b < 200
  · exact checkedRange_0_25 b hl (by omega)
  · exact checkedRange_25_51 b (by omega) hh

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 404 := by have := i.isLt; change i.val < 5653 at this; omega
  have h := checkedRange_0_51 (i.val/14) (Nat.zero_le _) (by omega) hi
  exact local_block_sound rootOK ((i.val/14)*14) 14 h i (by omega)

private theorem edgeMass : (∑ a, codeMass 7 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 7 a) = 23*7 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 18).all (fun a => decide (codeMass 7 a = (codeWeights 7 a : ℚ)/(23*7 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 6
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*7 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*7 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 7 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 7 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel)
    (fun j => row_cached_sound archivedBoundaryCache archived_boundary_cache_valid hint (numRows-1) 7 row 22 j (checked j)), endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.CachedNode7
