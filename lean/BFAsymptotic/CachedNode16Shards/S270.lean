import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2430 : block 2430 = true := by decide +kernel
private theorem block_2431 : block 2431 = true := by decide +kernel
private theorem block_2432 : block 2432 = true := by decide +kernel
private theorem block_2433 : block 2433 = true := by decide +kernel
private theorem block_2434 : block 2434 = true := by decide +kernel
private theorem block_2435 : block 2435 = true := by decide +kernel
private theorem block_2436 : block 2436 = true := by decide +kernel
private theorem block_2437 : block 2437 = true := by decide +kernel
private theorem block_2438 : block 2438 = true := by decide +kernel

theorem checked_S270 (b : ℕ) (hl : 2430 ≤ b) (hh : b < 2439) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2430 ∨ b = 2431 ∨ b = 2432 ∨ b = 2433 ∨ b = 2434 ∨ b = 2435 ∨ b = 2436 ∨ b = 2437 ∨ b = 2438 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2430
  · exact block_2431
  · exact block_2432
  · exact block_2433
  · exact block_2434
  · exact block_2435
  · exact block_2436
  · exact block_2437
  · exact block_2438

end BFAsymptotic.ExactNode.CachedNode16
