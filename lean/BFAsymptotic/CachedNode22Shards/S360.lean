import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5040 : block 5040 = true := by decide +kernel
private theorem block_5041 : block 5041 = true := by decide +kernel
private theorem block_5042 : block 5042 = true := by decide +kernel
private theorem block_5043 : block 5043 = true := by decide +kernel
private theorem block_5044 : block 5044 = true := by decide +kernel
private theorem block_5045 : block 5045 = true := by decide +kernel
private theorem block_5046 : block 5046 = true := by decide +kernel
private theorem block_5047 : block 5047 = true := by decide +kernel
private theorem block_5048 : block 5048 = true := by decide +kernel
private theorem block_5049 : block 5049 = true := by decide +kernel
private theorem block_5050 : block 5050 = true := by decide +kernel
private theorem block_5051 : block 5051 = true := by decide +kernel
private theorem block_5052 : block 5052 = true := by decide +kernel
private theorem block_5053 : block 5053 = true := by decide +kernel

theorem checked_S360 (b : ℕ) (hl : 5040 ≤ b) (hh : b < 5054) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5040 ∨ b = 5041 ∨ b = 5042 ∨ b = 5043 ∨ b = 5044 ∨ b = 5045 ∨ b = 5046 ∨ b = 5047 ∨ b = 5048 ∨ b = 5049 ∨ b = 5050 ∨ b = 5051 ∨ b = 5052 ∨ b = 5053 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5040
  · exact block_5041
  · exact block_5042
  · exact block_5043
  · exact block_5044
  · exact block_5045
  · exact block_5046
  · exact block_5047
  · exact block_5048
  · exact block_5049
  · exact block_5050
  · exact block_5051
  · exact block_5052
  · exact block_5053

end BFAsymptotic.ExactNode.CachedNode22
