import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8316 : block 8316 = true := by decide +kernel
private theorem block_8317 : block 8317 = true := by decide +kernel
private theorem block_8318 : block 8318 = true := by decide +kernel
private theorem block_8319 : block 8319 = true := by decide +kernel
private theorem block_8320 : block 8320 = true := by decide +kernel
private theorem block_8321 : block 8321 = true := by decide +kernel
private theorem block_8322 : block 8322 = true := by decide +kernel
private theorem block_8323 : block 8323 = true := by decide +kernel
private theorem block_8324 : block 8324 = true := by decide +kernel
private theorem block_8325 : block 8325 = true := by decide +kernel
private theorem block_8326 : block 8326 = true := by decide +kernel
private theorem block_8327 : block 8327 = true := by decide +kernel
private theorem block_8328 : block 8328 = true := by decide +kernel
private theorem block_8329 : block 8329 = true := by decide +kernel

theorem checked_S594 (b : ℕ) (hl : 8316 ≤ b) (hh : b < 8330) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8316 ∨ b = 8317 ∨ b = 8318 ∨ b = 8319 ∨ b = 8320 ∨ b = 8321 ∨ b = 8322 ∨ b = 8323 ∨ b = 8324 ∨ b = 8325 ∨ b = 8326 ∨ b = 8327 ∨ b = 8328 ∨ b = 8329 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8316
  · exact block_8317
  · exact block_8318
  · exact block_8319
  · exact block_8320
  · exact block_8321
  · exact block_8322
  · exact block_8323
  · exact block_8324
  · exact block_8325
  · exact block_8326
  · exact block_8327
  · exact block_8328
  · exact block_8329

end BFAsymptotic.ExactNode.CachedNode22
