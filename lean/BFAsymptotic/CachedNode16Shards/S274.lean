import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2466 : block 2466 = true := by decide +kernel
private theorem block_2467 : block 2467 = true := by decide +kernel
private theorem block_2468 : block 2468 = true := by decide +kernel
private theorem block_2469 : block 2469 = true := by decide +kernel
private theorem block_2470 : block 2470 = true := by decide +kernel
private theorem block_2471 : block 2471 = true := by decide +kernel
private theorem block_2472 : block 2472 = true := by decide +kernel
private theorem block_2473 : block 2473 = true := by decide +kernel
private theorem block_2474 : block 2474 = true := by decide +kernel

theorem checked_S274 (b : ℕ) (hl : 2466 ≤ b) (hh : b < 2475) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2466 ∨ b = 2467 ∨ b = 2468 ∨ b = 2469 ∨ b = 2470 ∨ b = 2471 ∨ b = 2472 ∨ b = 2473 ∨ b = 2474 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2466
  · exact block_2467
  · exact block_2468
  · exact block_2469
  · exact block_2470
  · exact block_2471
  · exact block_2472
  · exact block_2473
  · exact block_2474

end BFAsymptotic.ExactNode.CachedNode16
