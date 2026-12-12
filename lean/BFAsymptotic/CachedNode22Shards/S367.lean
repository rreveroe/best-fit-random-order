import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5138 : block 5138 = true := by decide +kernel
private theorem block_5139 : block 5139 = true := by decide +kernel
private theorem block_5140 : block 5140 = true := by decide +kernel
private theorem block_5141 : block 5141 = true := by decide +kernel
private theorem block_5142 : block 5142 = true := by decide +kernel
private theorem block_5143 : block 5143 = true := by decide +kernel
private theorem block_5144 : block 5144 = true := by decide +kernel
private theorem block_5145 : block 5145 = true := by decide +kernel
private theorem block_5146 : block 5146 = true := by decide +kernel
private theorem block_5147 : block 5147 = true := by decide +kernel
private theorem block_5148 : block 5148 = true := by decide +kernel
private theorem block_5149 : block 5149 = true := by decide +kernel
private theorem block_5150 : block 5150 = true := by decide +kernel
private theorem block_5151 : block 5151 = true := by decide +kernel

theorem checked_S367 (b : ℕ) (hl : 5138 ≤ b) (hh : b < 5152) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5138 ∨ b = 5139 ∨ b = 5140 ∨ b = 5141 ∨ b = 5142 ∨ b = 5143 ∨ b = 5144 ∨ b = 5145 ∨ b = 5146 ∨ b = 5147 ∨ b = 5148 ∨ b = 5149 ∨ b = 5150 ∨ b = 5151 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5138
  · exact block_5139
  · exact block_5140
  · exact block_5141
  · exact block_5142
  · exact block_5143
  · exact block_5144
  · exact block_5145
  · exact block_5146
  · exact block_5147
  · exact block_5148
  · exact block_5149
  · exact block_5150
  · exact block_5151

end BFAsymptotic.ExactNode.CachedNode22
