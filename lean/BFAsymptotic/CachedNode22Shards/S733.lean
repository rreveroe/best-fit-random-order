import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10262 : block 10262 = true := by decide +kernel
private theorem block_10263 : block 10263 = true := by decide +kernel
private theorem block_10264 : block 10264 = true := by decide +kernel
private theorem block_10265 : block 10265 = true := by decide +kernel
private theorem block_10266 : block 10266 = true := by decide +kernel
private theorem block_10267 : block 10267 = true := by decide +kernel
private theorem block_10268 : block 10268 = true := by decide +kernel
private theorem block_10269 : block 10269 = true := by decide +kernel
private theorem block_10270 : block 10270 = true := by decide +kernel
private theorem block_10271 : block 10271 = true := by decide +kernel
private theorem block_10272 : block 10272 = true := by decide +kernel
private theorem block_10273 : block 10273 = true := by decide +kernel
private theorem block_10274 : block 10274 = true := by decide +kernel
private theorem block_10275 : block 10275 = true := by decide +kernel

theorem checked_S733 (b : ℕ) (hl : 10262 ≤ b) (hh : b < 10276) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10262 ∨ b = 10263 ∨ b = 10264 ∨ b = 10265 ∨ b = 10266 ∨ b = 10267 ∨ b = 10268 ∨ b = 10269 ∨ b = 10270 ∨ b = 10271 ∨ b = 10272 ∨ b = 10273 ∨ b = 10274 ∨ b = 10275 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10262
  · exact block_10263
  · exact block_10264
  · exact block_10265
  · exact block_10266
  · exact block_10267
  · exact block_10268
  · exact block_10269
  · exact block_10270
  · exact block_10271
  · exact block_10272
  · exact block_10273
  · exact block_10274
  · exact block_10275

end BFAsymptotic.ExactNode.CachedNode22
