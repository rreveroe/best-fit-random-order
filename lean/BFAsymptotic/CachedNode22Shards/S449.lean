import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6286 : block 6286 = true := by decide +kernel
private theorem block_6287 : block 6287 = true := by decide +kernel
private theorem block_6288 : block 6288 = true := by decide +kernel
private theorem block_6289 : block 6289 = true := by decide +kernel
private theorem block_6290 : block 6290 = true := by decide +kernel
private theorem block_6291 : block 6291 = true := by decide +kernel
private theorem block_6292 : block 6292 = true := by decide +kernel
private theorem block_6293 : block 6293 = true := by decide +kernel
private theorem block_6294 : block 6294 = true := by decide +kernel
private theorem block_6295 : block 6295 = true := by decide +kernel
private theorem block_6296 : block 6296 = true := by decide +kernel
private theorem block_6297 : block 6297 = true := by decide +kernel
private theorem block_6298 : block 6298 = true := by decide +kernel
private theorem block_6299 : block 6299 = true := by decide +kernel

theorem checked_S449 (b : ℕ) (hl : 6286 ≤ b) (hh : b < 6300) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6286 ∨ b = 6287 ∨ b = 6288 ∨ b = 6289 ∨ b = 6290 ∨ b = 6291 ∨ b = 6292 ∨ b = 6293 ∨ b = 6294 ∨ b = 6295 ∨ b = 6296 ∨ b = 6297 ∨ b = 6298 ∨ b = 6299 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6286
  · exact block_6287
  · exact block_6288
  · exact block_6289
  · exact block_6290
  · exact block_6291
  · exact block_6292
  · exact block_6293
  · exact block_6294
  · exact block_6295
  · exact block_6296
  · exact block_6297
  · exact block_6298
  · exact block_6299

end BFAsymptotic.ExactNode.CachedNode22
