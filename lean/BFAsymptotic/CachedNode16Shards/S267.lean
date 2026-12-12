import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2403 : block 2403 = true := by decide +kernel
private theorem block_2404 : block 2404 = true := by decide +kernel
private theorem block_2405 : block 2405 = true := by decide +kernel
private theorem block_2406 : block 2406 = true := by decide +kernel
private theorem block_2407 : block 2407 = true := by decide +kernel
private theorem block_2408 : block 2408 = true := by decide +kernel
private theorem block_2409 : block 2409 = true := by decide +kernel
private theorem block_2410 : block 2410 = true := by decide +kernel
private theorem block_2411 : block 2411 = true := by decide +kernel

theorem checked_S267 (b : ℕ) (hl : 2403 ≤ b) (hh : b < 2412) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2403 ∨ b = 2404 ∨ b = 2405 ∨ b = 2406 ∨ b = 2407 ∨ b = 2408 ∨ b = 2409 ∨ b = 2410 ∨ b = 2411 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2403
  · exact block_2404
  · exact block_2405
  · exact block_2406
  · exact block_2407
  · exact block_2408
  · exact block_2409
  · exact block_2410
  · exact block_2411

end BFAsymptotic.ExactNode.CachedNode16
