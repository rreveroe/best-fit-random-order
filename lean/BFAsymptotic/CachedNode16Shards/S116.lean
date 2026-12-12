import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1044 : block 1044 = true := by decide +kernel
private theorem block_1045 : block 1045 = true := by decide +kernel
private theorem block_1046 : block 1046 = true := by decide +kernel
private theorem block_1047 : block 1047 = true := by decide +kernel
private theorem block_1048 : block 1048 = true := by decide +kernel
private theorem block_1049 : block 1049 = true := by decide +kernel
private theorem block_1050 : block 1050 = true := by decide +kernel
private theorem block_1051 : block 1051 = true := by decide +kernel
private theorem block_1052 : block 1052 = true := by decide +kernel

theorem checked_S116 (b : ℕ) (hl : 1044 ≤ b) (hh : b < 1053) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1044 ∨ b = 1045 ∨ b = 1046 ∨ b = 1047 ∨ b = 1048 ∨ b = 1049 ∨ b = 1050 ∨ b = 1051 ∨ b = 1052 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1044
  · exact block_1045
  · exact block_1046
  · exact block_1047
  · exact block_1048
  · exact block_1049
  · exact block_1050
  · exact block_1051
  · exact block_1052

end BFAsymptotic.ExactNode.CachedNode16
