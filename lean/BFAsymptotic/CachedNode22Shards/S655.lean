import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9170 : block 9170 = true := by decide +kernel
private theorem block_9171 : block 9171 = true := by decide +kernel
private theorem block_9172 : block 9172 = true := by decide +kernel
private theorem block_9173 : block 9173 = true := by decide +kernel
private theorem block_9174 : block 9174 = true := by decide +kernel
private theorem block_9175 : block 9175 = true := by decide +kernel
private theorem block_9176 : block 9176 = true := by decide +kernel
private theorem block_9177 : block 9177 = true := by decide +kernel
private theorem block_9178 : block 9178 = true := by decide +kernel
private theorem block_9179 : block 9179 = true := by decide +kernel
private theorem block_9180 : block 9180 = true := by decide +kernel
private theorem block_9181 : block 9181 = true := by decide +kernel
private theorem block_9182 : block 9182 = true := by decide +kernel
private theorem block_9183 : block 9183 = true := by decide +kernel

theorem checked_S655 (b : ℕ) (hl : 9170 ≤ b) (hh : b < 9184) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9170 ∨ b = 9171 ∨ b = 9172 ∨ b = 9173 ∨ b = 9174 ∨ b = 9175 ∨ b = 9176 ∨ b = 9177 ∨ b = 9178 ∨ b = 9179 ∨ b = 9180 ∨ b = 9181 ∨ b = 9182 ∨ b = 9183 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9170
  · exact block_9171
  · exact block_9172
  · exact block_9173
  · exact block_9174
  · exact block_9175
  · exact block_9176
  · exact block_9177
  · exact block_9178
  · exact block_9179
  · exact block_9180
  · exact block_9181
  · exact block_9182
  · exact block_9183

end BFAsymptotic.ExactNode.CachedNode22
