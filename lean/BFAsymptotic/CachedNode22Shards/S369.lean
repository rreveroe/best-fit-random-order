import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5166 : block 5166 = true := by decide +kernel
private theorem block_5167 : block 5167 = true := by decide +kernel
private theorem block_5168 : block 5168 = true := by decide +kernel
private theorem block_5169 : block 5169 = true := by decide +kernel
private theorem block_5170 : block 5170 = true := by decide +kernel
private theorem block_5171 : block 5171 = true := by decide +kernel
private theorem block_5172 : block 5172 = true := by decide +kernel
private theorem block_5173 : block 5173 = true := by decide +kernel
private theorem block_5174 : block 5174 = true := by decide +kernel
private theorem block_5175 : block 5175 = true := by decide +kernel
private theorem block_5176 : block 5176 = true := by decide +kernel
private theorem block_5177 : block 5177 = true := by decide +kernel
private theorem block_5178 : block 5178 = true := by decide +kernel
private theorem block_5179 : block 5179 = true := by decide +kernel

theorem checked_S369 (b : ℕ) (hl : 5166 ≤ b) (hh : b < 5180) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5166 ∨ b = 5167 ∨ b = 5168 ∨ b = 5169 ∨ b = 5170 ∨ b = 5171 ∨ b = 5172 ∨ b = 5173 ∨ b = 5174 ∨ b = 5175 ∨ b = 5176 ∨ b = 5177 ∨ b = 5178 ∨ b = 5179 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5166
  · exact block_5167
  · exact block_5168
  · exact block_5169
  · exact block_5170
  · exact block_5171
  · exact block_5172
  · exact block_5173
  · exact block_5174
  · exact block_5175
  · exact block_5176
  · exact block_5177
  · exact block_5178
  · exact block_5179

end BFAsymptotic.ExactNode.CachedNode22
