import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6272 : block 6272 = true := by decide +kernel
private theorem block_6273 : block 6273 = true := by decide +kernel
private theorem block_6274 : block 6274 = true := by decide +kernel
private theorem block_6275 : block 6275 = true := by decide +kernel
private theorem block_6276 : block 6276 = true := by decide +kernel
private theorem block_6277 : block 6277 = true := by decide +kernel
private theorem block_6278 : block 6278 = true := by decide +kernel
private theorem block_6279 : block 6279 = true := by decide +kernel
private theorem block_6280 : block 6280 = true := by decide +kernel
private theorem block_6281 : block 6281 = true := by decide +kernel
private theorem block_6282 : block 6282 = true := by decide +kernel
private theorem block_6283 : block 6283 = true := by decide +kernel
private theorem block_6284 : block 6284 = true := by decide +kernel
private theorem block_6285 : block 6285 = true := by decide +kernel

theorem checked_S448 (b : ℕ) (hl : 6272 ≤ b) (hh : b < 6286) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6272 ∨ b = 6273 ∨ b = 6274 ∨ b = 6275 ∨ b = 6276 ∨ b = 6277 ∨ b = 6278 ∨ b = 6279 ∨ b = 6280 ∨ b = 6281 ∨ b = 6282 ∨ b = 6283 ∨ b = 6284 ∨ b = 6285 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6272
  · exact block_6273
  · exact block_6274
  · exact block_6275
  · exact block_6276
  · exact block_6277
  · exact block_6278
  · exact block_6279
  · exact block_6280
  · exact block_6281
  · exact block_6282
  · exact block_6283
  · exact block_6284
  · exact block_6285

end BFAsymptotic.ExactNode.CachedNode22
