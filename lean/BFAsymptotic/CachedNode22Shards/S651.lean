import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9114 : block 9114 = true := by decide +kernel
private theorem block_9115 : block 9115 = true := by decide +kernel
private theorem block_9116 : block 9116 = true := by decide +kernel
private theorem block_9117 : block 9117 = true := by decide +kernel
private theorem block_9118 : block 9118 = true := by decide +kernel
private theorem block_9119 : block 9119 = true := by decide +kernel
private theorem block_9120 : block 9120 = true := by decide +kernel
private theorem block_9121 : block 9121 = true := by decide +kernel
private theorem block_9122 : block 9122 = true := by decide +kernel
private theorem block_9123 : block 9123 = true := by decide +kernel
private theorem block_9124 : block 9124 = true := by decide +kernel
private theorem block_9125 : block 9125 = true := by decide +kernel
private theorem block_9126 : block 9126 = true := by decide +kernel
private theorem block_9127 : block 9127 = true := by decide +kernel

theorem checked_S651 (b : ℕ) (hl : 9114 ≤ b) (hh : b < 9128) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9114 ∨ b = 9115 ∨ b = 9116 ∨ b = 9117 ∨ b = 9118 ∨ b = 9119 ∨ b = 9120 ∨ b = 9121 ∨ b = 9122 ∨ b = 9123 ∨ b = 9124 ∨ b = 9125 ∨ b = 9126 ∨ b = 9127 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9114
  · exact block_9115
  · exact block_9116
  · exact block_9117
  · exact block_9118
  · exact block_9119
  · exact block_9120
  · exact block_9121
  · exact block_9122
  · exact block_9123
  · exact block_9124
  · exact block_9125
  · exact block_9126
  · exact block_9127

end BFAsymptotic.ExactNode.CachedNode22
