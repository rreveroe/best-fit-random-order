import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6104 : block 6104 = true := by decide +kernel
private theorem block_6105 : block 6105 = true := by decide +kernel
private theorem block_6106 : block 6106 = true := by decide +kernel
private theorem block_6107 : block 6107 = true := by decide +kernel
private theorem block_6108 : block 6108 = true := by decide +kernel
private theorem block_6109 : block 6109 = true := by decide +kernel
private theorem block_6110 : block 6110 = true := by decide +kernel
private theorem block_6111 : block 6111 = true := by decide +kernel
private theorem block_6112 : block 6112 = true := by decide +kernel
private theorem block_6113 : block 6113 = true := by decide +kernel
private theorem block_6114 : block 6114 = true := by decide +kernel
private theorem block_6115 : block 6115 = true := by decide +kernel
private theorem block_6116 : block 6116 = true := by decide +kernel
private theorem block_6117 : block 6117 = true := by decide +kernel

theorem checked_S436 (b : ℕ) (hl : 6104 ≤ b) (hh : b < 6118) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6104 ∨ b = 6105 ∨ b = 6106 ∨ b = 6107 ∨ b = 6108 ∨ b = 6109 ∨ b = 6110 ∨ b = 6111 ∨ b = 6112 ∨ b = 6113 ∨ b = 6114 ∨ b = 6115 ∨ b = 6116 ∨ b = 6117 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6104
  · exact block_6105
  · exact block_6106
  · exact block_6107
  · exact block_6108
  · exact block_6109
  · exact block_6110
  · exact block_6111
  · exact block_6112
  · exact block_6113
  · exact block_6114
  · exact block_6115
  · exact block_6116
  · exact block_6117

end BFAsymptotic.ExactNode.CachedNode22
