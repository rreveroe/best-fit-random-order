import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11270 : block 11270 = true := by decide +kernel
private theorem block_11271 : block 11271 = true := by decide +kernel
private theorem block_11272 : block 11272 = true := by decide +kernel
private theorem block_11273 : block 11273 = true := by decide +kernel
private theorem block_11274 : block 11274 = true := by decide +kernel
private theorem block_11275 : block 11275 = true := by decide +kernel
private theorem block_11276 : block 11276 = true := by decide +kernel
private theorem block_11277 : block 11277 = true := by decide +kernel
private theorem block_11278 : block 11278 = true := by decide +kernel
private theorem block_11279 : block 11279 = true := by decide +kernel
private theorem block_11280 : block 11280 = true := by decide +kernel
private theorem block_11281 : block 11281 = true := by decide +kernel
private theorem block_11282 : block 11282 = true := by decide +kernel
private theorem block_11283 : block 11283 = true := by decide +kernel

theorem checked_S805 (b : ℕ) (hl : 11270 ≤ b) (hh : b < 11284) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11270 ∨ b = 11271 ∨ b = 11272 ∨ b = 11273 ∨ b = 11274 ∨ b = 11275 ∨ b = 11276 ∨ b = 11277 ∨ b = 11278 ∨ b = 11279 ∨ b = 11280 ∨ b = 11281 ∨ b = 11282 ∨ b = 11283 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11270
  · exact block_11271
  · exact block_11272
  · exact block_11273
  · exact block_11274
  · exact block_11275
  · exact block_11276
  · exact block_11277
  · exact block_11278
  · exact block_11279
  · exact block_11280
  · exact block_11281
  · exact block_11282
  · exact block_11283

end BFAsymptotic.ExactNode.CachedNode22
