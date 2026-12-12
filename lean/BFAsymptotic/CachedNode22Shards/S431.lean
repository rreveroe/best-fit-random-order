import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6034 : block 6034 = true := by decide +kernel
private theorem block_6035 : block 6035 = true := by decide +kernel
private theorem block_6036 : block 6036 = true := by decide +kernel
private theorem block_6037 : block 6037 = true := by decide +kernel
private theorem block_6038 : block 6038 = true := by decide +kernel
private theorem block_6039 : block 6039 = true := by decide +kernel
private theorem block_6040 : block 6040 = true := by decide +kernel
private theorem block_6041 : block 6041 = true := by decide +kernel
private theorem block_6042 : block 6042 = true := by decide +kernel
private theorem block_6043 : block 6043 = true := by decide +kernel
private theorem block_6044 : block 6044 = true := by decide +kernel
private theorem block_6045 : block 6045 = true := by decide +kernel
private theorem block_6046 : block 6046 = true := by decide +kernel
private theorem block_6047 : block 6047 = true := by decide +kernel

theorem checked_S431 (b : ℕ) (hl : 6034 ≤ b) (hh : b < 6048) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6034 ∨ b = 6035 ∨ b = 6036 ∨ b = 6037 ∨ b = 6038 ∨ b = 6039 ∨ b = 6040 ∨ b = 6041 ∨ b = 6042 ∨ b = 6043 ∨ b = 6044 ∨ b = 6045 ∨ b = 6046 ∨ b = 6047 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6034
  · exact block_6035
  · exact block_6036
  · exact block_6037
  · exact block_6038
  · exact block_6039
  · exact block_6040
  · exact block_6041
  · exact block_6042
  · exact block_6043
  · exact block_6044
  · exact block_6045
  · exact block_6046
  · exact block_6047

end BFAsymptotic.ExactNode.CachedNode22
