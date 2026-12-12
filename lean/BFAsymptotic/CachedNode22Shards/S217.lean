import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3038 : block 3038 = true := by decide +kernel
private theorem block_3039 : block 3039 = true := by decide +kernel
private theorem block_3040 : block 3040 = true := by decide +kernel
private theorem block_3041 : block 3041 = true := by decide +kernel
private theorem block_3042 : block 3042 = true := by decide +kernel
private theorem block_3043 : block 3043 = true := by decide +kernel
private theorem block_3044 : block 3044 = true := by decide +kernel
private theorem block_3045 : block 3045 = true := by decide +kernel
private theorem block_3046 : block 3046 = true := by decide +kernel
private theorem block_3047 : block 3047 = true := by decide +kernel
private theorem block_3048 : block 3048 = true := by decide +kernel
private theorem block_3049 : block 3049 = true := by decide +kernel
private theorem block_3050 : block 3050 = true := by decide +kernel
private theorem block_3051 : block 3051 = true := by decide +kernel

theorem checked_S217 (b : ℕ) (hl : 3038 ≤ b) (hh : b < 3052) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3038 ∨ b = 3039 ∨ b = 3040 ∨ b = 3041 ∨ b = 3042 ∨ b = 3043 ∨ b = 3044 ∨ b = 3045 ∨ b = 3046 ∨ b = 3047 ∨ b = 3048 ∨ b = 3049 ∨ b = 3050 ∨ b = 3051 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3038
  · exact block_3039
  · exact block_3040
  · exact block_3041
  · exact block_3042
  · exact block_3043
  · exact block_3044
  · exact block_3045
  · exact block_3046
  · exact block_3047
  · exact block_3048
  · exact block_3049
  · exact block_3050
  · exact block_3051

end BFAsymptotic.ExactNode.CachedNode22
