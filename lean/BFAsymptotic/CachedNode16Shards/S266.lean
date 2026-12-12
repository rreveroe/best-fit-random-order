import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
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

theorem checked_S266 (b : ℕ) (hl : 2394 ≤ b) (hh : b < 2403) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2394 ∨ b = 2395 ∨ b = 2396 ∨ b = 2397 ∨ b = 2398 ∨ b = 2399 ∨ b = 2400 ∨ b = 2401 ∨ b = 2402 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2394
  · exact block_2395
  · exact block_2396
  · exact block_2397
  · exact block_2398
  · exact block_2399
  · exact block_2400
  · exact block_2401
  · exact block_2402

end BFAsymptotic.ExactNode.CachedNode16
