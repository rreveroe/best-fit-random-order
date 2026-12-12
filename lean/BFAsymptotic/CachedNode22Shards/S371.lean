import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5194 : block 5194 = true := by decide +kernel
private theorem block_5195 : block 5195 = true := by decide +kernel
private theorem block_5196 : block 5196 = true := by decide +kernel
private theorem block_5197 : block 5197 = true := by decide +kernel
private theorem block_5198 : block 5198 = true := by decide +kernel
private theorem block_5199 : block 5199 = true := by decide +kernel
private theorem block_5200 : block 5200 = true := by decide +kernel
private theorem block_5201 : block 5201 = true := by decide +kernel
private theorem block_5202 : block 5202 = true := by decide +kernel
private theorem block_5203 : block 5203 = true := by decide +kernel
private theorem block_5204 : block 5204 = true := by decide +kernel
private theorem block_5205 : block 5205 = true := by decide +kernel
private theorem block_5206 : block 5206 = true := by decide +kernel
private theorem block_5207 : block 5207 = true := by decide +kernel

theorem checked_S371 (b : ℕ) (hl : 5194 ≤ b) (hh : b < 5208) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5194 ∨ b = 5195 ∨ b = 5196 ∨ b = 5197 ∨ b = 5198 ∨ b = 5199 ∨ b = 5200 ∨ b = 5201 ∨ b = 5202 ∨ b = 5203 ∨ b = 5204 ∨ b = 5205 ∨ b = 5206 ∨ b = 5207 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5194
  · exact block_5195
  · exact block_5196
  · exact block_5197
  · exact block_5198
  · exact block_5199
  · exact block_5200
  · exact block_5201
  · exact block_5202
  · exact block_5203
  · exact block_5204
  · exact block_5205
  · exact block_5206
  · exact block_5207

end BFAsymptotic.ExactNode.CachedNode22
