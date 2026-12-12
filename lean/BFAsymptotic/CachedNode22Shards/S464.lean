import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6496 : block 6496 = true := by decide +kernel
private theorem block_6497 : block 6497 = true := by decide +kernel
private theorem block_6498 : block 6498 = true := by decide +kernel
private theorem block_6499 : block 6499 = true := by decide +kernel
private theorem block_6500 : block 6500 = true := by decide +kernel
private theorem block_6501 : block 6501 = true := by decide +kernel
private theorem block_6502 : block 6502 = true := by decide +kernel
private theorem block_6503 : block 6503 = true := by decide +kernel
private theorem block_6504 : block 6504 = true := by decide +kernel
private theorem block_6505 : block 6505 = true := by decide +kernel
private theorem block_6506 : block 6506 = true := by decide +kernel
private theorem block_6507 : block 6507 = true := by decide +kernel
private theorem block_6508 : block 6508 = true := by decide +kernel
private theorem block_6509 : block 6509 = true := by decide +kernel

theorem checked_S464 (b : ℕ) (hl : 6496 ≤ b) (hh : b < 6510) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6496 ∨ b = 6497 ∨ b = 6498 ∨ b = 6499 ∨ b = 6500 ∨ b = 6501 ∨ b = 6502 ∨ b = 6503 ∨ b = 6504 ∨ b = 6505 ∨ b = 6506 ∨ b = 6507 ∨ b = 6508 ∨ b = 6509 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6496
  · exact block_6497
  · exact block_6498
  · exact block_6499
  · exact block_6500
  · exact block_6501
  · exact block_6502
  · exact block_6503
  · exact block_6504
  · exact block_6505
  · exact block_6506
  · exact block_6507
  · exact block_6508
  · exact block_6509

end BFAsymptotic.ExactNode.CachedNode22
