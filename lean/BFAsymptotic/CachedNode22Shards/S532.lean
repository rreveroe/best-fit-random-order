import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7448 : block 7448 = true := by decide +kernel
private theorem block_7449 : block 7449 = true := by decide +kernel
private theorem block_7450 : block 7450 = true := by decide +kernel
private theorem block_7451 : block 7451 = true := by decide +kernel
private theorem block_7452 : block 7452 = true := by decide +kernel
private theorem block_7453 : block 7453 = true := by decide +kernel
private theorem block_7454 : block 7454 = true := by decide +kernel
private theorem block_7455 : block 7455 = true := by decide +kernel
private theorem block_7456 : block 7456 = true := by decide +kernel
private theorem block_7457 : block 7457 = true := by decide +kernel
private theorem block_7458 : block 7458 = true := by decide +kernel
private theorem block_7459 : block 7459 = true := by decide +kernel
private theorem block_7460 : block 7460 = true := by decide +kernel
private theorem block_7461 : block 7461 = true := by decide +kernel

theorem checked_S532 (b : ℕ) (hl : 7448 ≤ b) (hh : b < 7462) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7448 ∨ b = 7449 ∨ b = 7450 ∨ b = 7451 ∨ b = 7452 ∨ b = 7453 ∨ b = 7454 ∨ b = 7455 ∨ b = 7456 ∨ b = 7457 ∨ b = 7458 ∨ b = 7459 ∨ b = 7460 ∨ b = 7461 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7448
  · exact block_7449
  · exact block_7450
  · exact block_7451
  · exact block_7452
  · exact block_7453
  · exact block_7454
  · exact block_7455
  · exact block_7456
  · exact block_7457
  · exact block_7458
  · exact block_7459
  · exact block_7460
  · exact block_7461

end BFAsymptotic.ExactNode.CachedNode22
