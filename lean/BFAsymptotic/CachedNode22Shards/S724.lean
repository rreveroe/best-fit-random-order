import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10136 : block 10136 = true := by decide +kernel
private theorem block_10137 : block 10137 = true := by decide +kernel
private theorem block_10138 : block 10138 = true := by decide +kernel
private theorem block_10139 : block 10139 = true := by decide +kernel
private theorem block_10140 : block 10140 = true := by decide +kernel
private theorem block_10141 : block 10141 = true := by decide +kernel
private theorem block_10142 : block 10142 = true := by decide +kernel
private theorem block_10143 : block 10143 = true := by decide +kernel
private theorem block_10144 : block 10144 = true := by decide +kernel
private theorem block_10145 : block 10145 = true := by decide +kernel
private theorem block_10146 : block 10146 = true := by decide +kernel
private theorem block_10147 : block 10147 = true := by decide +kernel
private theorem block_10148 : block 10148 = true := by decide +kernel
private theorem block_10149 : block 10149 = true := by decide +kernel

theorem checked_S724 (b : ℕ) (hl : 10136 ≤ b) (hh : b < 10150) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10136 ∨ b = 10137 ∨ b = 10138 ∨ b = 10139 ∨ b = 10140 ∨ b = 10141 ∨ b = 10142 ∨ b = 10143 ∨ b = 10144 ∨ b = 10145 ∨ b = 10146 ∨ b = 10147 ∨ b = 10148 ∨ b = 10149 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10136
  · exact block_10137
  · exact block_10138
  · exact block_10139
  · exact block_10140
  · exact block_10141
  · exact block_10142
  · exact block_10143
  · exact block_10144
  · exact block_10145
  · exact block_10146
  · exact block_10147
  · exact block_10148
  · exact block_10149

end BFAsymptotic.ExactNode.CachedNode22
