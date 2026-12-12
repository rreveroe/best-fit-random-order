import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8106 : block 8106 = true := by decide +kernel
private theorem block_8107 : block 8107 = true := by decide +kernel
private theorem block_8108 : block 8108 = true := by decide +kernel
private theorem block_8109 : block 8109 = true := by decide +kernel
private theorem block_8110 : block 8110 = true := by decide +kernel
private theorem block_8111 : block 8111 = true := by decide +kernel
private theorem block_8112 : block 8112 = true := by decide +kernel
private theorem block_8113 : block 8113 = true := by decide +kernel
private theorem block_8114 : block 8114 = true := by decide +kernel
private theorem block_8115 : block 8115 = true := by decide +kernel
private theorem block_8116 : block 8116 = true := by decide +kernel
private theorem block_8117 : block 8117 = true := by decide +kernel
private theorem block_8118 : block 8118 = true := by decide +kernel
private theorem block_8119 : block 8119 = true := by decide +kernel

theorem checked_S579 (b : ℕ) (hl : 8106 ≤ b) (hh : b < 8120) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8106 ∨ b = 8107 ∨ b = 8108 ∨ b = 8109 ∨ b = 8110 ∨ b = 8111 ∨ b = 8112 ∨ b = 8113 ∨ b = 8114 ∨ b = 8115 ∨ b = 8116 ∨ b = 8117 ∨ b = 8118 ∨ b = 8119 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8106
  · exact block_8107
  · exact block_8108
  · exact block_8109
  · exact block_8110
  · exact block_8111
  · exact block_8112
  · exact block_8113
  · exact block_8114
  · exact block_8115
  · exact block_8116
  · exact block_8117
  · exact block_8118
  · exact block_8119

end BFAsymptotic.ExactNode.CachedNode22
