import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3262 : block 3262 = true := by decide +kernel
private theorem block_3263 : block 3263 = true := by decide +kernel
private theorem block_3264 : block 3264 = true := by decide +kernel
private theorem block_3265 : block 3265 = true := by decide +kernel
private theorem block_3266 : block 3266 = true := by decide +kernel
private theorem block_3267 : block 3267 = true := by decide +kernel
private theorem block_3268 : block 3268 = true := by decide +kernel
private theorem block_3269 : block 3269 = true := by decide +kernel
private theorem block_3270 : block 3270 = true := by decide +kernel
private theorem block_3271 : block 3271 = true := by decide +kernel
private theorem block_3272 : block 3272 = true := by decide +kernel
private theorem block_3273 : block 3273 = true := by decide +kernel
private theorem block_3274 : block 3274 = true := by decide +kernel
private theorem block_3275 : block 3275 = true := by decide +kernel

theorem checked_S233 (b : ℕ) (hl : 3262 ≤ b) (hh : b < 3276) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3262 ∨ b = 3263 ∨ b = 3264 ∨ b = 3265 ∨ b = 3266 ∨ b = 3267 ∨ b = 3268 ∨ b = 3269 ∨ b = 3270 ∨ b = 3271 ∨ b = 3272 ∨ b = 3273 ∨ b = 3274 ∨ b = 3275 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3262
  · exact block_3263
  · exact block_3264
  · exact block_3265
  · exact block_3266
  · exact block_3267
  · exact block_3268
  · exact block_3269
  · exact block_3270
  · exact block_3271
  · exact block_3272
  · exact block_3273
  · exact block_3274
  · exact block_3275

end BFAsymptotic.ExactNode.CachedNode22
