import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5264 : block 5264 = true := by decide +kernel
private theorem block_5265 : block 5265 = true := by decide +kernel
private theorem block_5266 : block 5266 = true := by decide +kernel
private theorem block_5267 : block 5267 = true := by decide +kernel
private theorem block_5268 : block 5268 = true := by decide +kernel
private theorem block_5269 : block 5269 = true := by decide +kernel
private theorem block_5270 : block 5270 = true := by decide +kernel
private theorem block_5271 : block 5271 = true := by decide +kernel
private theorem block_5272 : block 5272 = true := by decide +kernel
private theorem block_5273 : block 5273 = true := by decide +kernel
private theorem block_5274 : block 5274 = true := by decide +kernel
private theorem block_5275 : block 5275 = true := by decide +kernel
private theorem block_5276 : block 5276 = true := by decide +kernel
private theorem block_5277 : block 5277 = true := by decide +kernel

theorem checked_S376 (b : ℕ) (hl : 5264 ≤ b) (hh : b < 5278) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5264 ∨ b = 5265 ∨ b = 5266 ∨ b = 5267 ∨ b = 5268 ∨ b = 5269 ∨ b = 5270 ∨ b = 5271 ∨ b = 5272 ∨ b = 5273 ∨ b = 5274 ∨ b = 5275 ∨ b = 5276 ∨ b = 5277 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5264
  · exact block_5265
  · exact block_5266
  · exact block_5267
  · exact block_5268
  · exact block_5269
  · exact block_5270
  · exact block_5271
  · exact block_5272
  · exact block_5273
  · exact block_5274
  · exact block_5275
  · exact block_5276
  · exact block_5277

end BFAsymptotic.ExactNode.CachedNode22
