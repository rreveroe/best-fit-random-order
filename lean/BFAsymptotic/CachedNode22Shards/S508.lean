import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7112 : block 7112 = true := by decide +kernel
private theorem block_7113 : block 7113 = true := by decide +kernel
private theorem block_7114 : block 7114 = true := by decide +kernel
private theorem block_7115 : block 7115 = true := by decide +kernel
private theorem block_7116 : block 7116 = true := by decide +kernel
private theorem block_7117 : block 7117 = true := by decide +kernel
private theorem block_7118 : block 7118 = true := by decide +kernel
private theorem block_7119 : block 7119 = true := by decide +kernel
private theorem block_7120 : block 7120 = true := by decide +kernel
private theorem block_7121 : block 7121 = true := by decide +kernel
private theorem block_7122 : block 7122 = true := by decide +kernel
private theorem block_7123 : block 7123 = true := by decide +kernel
private theorem block_7124 : block 7124 = true := by decide +kernel
private theorem block_7125 : block 7125 = true := by decide +kernel

theorem checked_S508 (b : ℕ) (hl : 7112 ≤ b) (hh : b < 7126) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7112 ∨ b = 7113 ∨ b = 7114 ∨ b = 7115 ∨ b = 7116 ∨ b = 7117 ∨ b = 7118 ∨ b = 7119 ∨ b = 7120 ∨ b = 7121 ∨ b = 7122 ∨ b = 7123 ∨ b = 7124 ∨ b = 7125 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7112
  · exact block_7113
  · exact block_7114
  · exact block_7115
  · exact block_7116
  · exact block_7117
  · exact block_7118
  · exact block_7119
  · exact block_7120
  · exact block_7121
  · exact block_7122
  · exact block_7123
  · exact block_7124
  · exact block_7125

end BFAsymptotic.ExactNode.CachedNode22
