import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2513 : block 2513 = true := by decide +kernel
private theorem block_2514 : block 2514 = true := by decide +kernel
private theorem block_2515 : block 2515 = true := by decide +kernel
private theorem block_2516 : block 2516 = true := by decide +kernel
private theorem block_2517 : block 2517 = true := by decide +kernel
private theorem block_2518 : block 2518 = true := by decide +kernel
private theorem block_2519 : block 2519 = true := by decide +kernel

theorem checked_S359 (b : ℕ) (hl : 2513 ≤ b) (hh : b < 2520) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2513 ∨ b = 2514 ∨ b = 2515 ∨ b = 2516 ∨ b = 2517 ∨ b = 2518 ∨ b = 2519 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2513
  · exact block_2514
  · exact block_2515
  · exact block_2516
  · exact block_2517
  · exact block_2518
  · exact block_2519

end BFAsymptotic.ExactNode.CachedNode15Sorted
