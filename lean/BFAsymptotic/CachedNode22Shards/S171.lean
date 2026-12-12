import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2394 : block 2394 = true := by decide +kernel
private theorem block_2395 : block 2395 = true := by decide +kernel
private theorem block_2396 : block 2396 = true := by decide +kernel
private theorem block_2397 : block 2397 = true := by decide +kernel
private theorem block_2398 : block 2398 = true := by decide +kernel
private theorem block_2399 : block 2399 = true := by decide +kernel
private theorem block_2400 : block 2400 = true := by decide +kernel
private theorem block_2401 : block 2401 = true := by decide +kernel
private theorem block_2402 : block 2402 = true := by decide +kernel
private theorem block_2403 : block 2403 = true := by decide +kernel
private theorem block_2404 : block 2404 = true := by decide +kernel
private theorem block_2405 : block 2405 = true := by decide +kernel
private theorem block_2406 : block 2406 = true := by decide +kernel
private theorem block_2407 : block 2407 = true := by decide +kernel

theorem checked_S171 (b : ℕ) (hl : 2394 ≤ b) (hh : b < 2408) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2394 ∨ b = 2395 ∨ b = 2396 ∨ b = 2397 ∨ b = 2398 ∨ b = 2399 ∨ b = 2400 ∨ b = 2401 ∨ b = 2402 ∨ b = 2403 ∨ b = 2404 ∨ b = 2405 ∨ b = 2406 ∨ b = 2407 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2394
  · exact block_2395
  · exact block_2396
  · exact block_2397
  · exact block_2398
  · exact block_2399
  · exact block_2400
  · exact block_2401
  · exact block_2402
  · exact block_2403
  · exact block_2404
  · exact block_2405
  · exact block_2406
  · exact block_2407

end BFAsymptotic.ExactNode.CachedNode22
