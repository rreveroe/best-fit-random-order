import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5530 : block 5530 = true := by decide +kernel
private theorem block_5531 : block 5531 = true := by decide +kernel
private theorem block_5532 : block 5532 = true := by decide +kernel
private theorem block_5533 : block 5533 = true := by decide +kernel
private theorem block_5534 : block 5534 = true := by decide +kernel
private theorem block_5535 : block 5535 = true := by decide +kernel
private theorem block_5536 : block 5536 = true := by decide +kernel
private theorem block_5537 : block 5537 = true := by decide +kernel
private theorem block_5538 : block 5538 = true := by decide +kernel
private theorem block_5539 : block 5539 = true := by decide +kernel
private theorem block_5540 : block 5540 = true := by decide +kernel
private theorem block_5541 : block 5541 = true := by decide +kernel
private theorem block_5542 : block 5542 = true := by decide +kernel
private theorem block_5543 : block 5543 = true := by decide +kernel

theorem checked_S395 (b : ℕ) (hl : 5530 ≤ b) (hh : b < 5544) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5530 ∨ b = 5531 ∨ b = 5532 ∨ b = 5533 ∨ b = 5534 ∨ b = 5535 ∨ b = 5536 ∨ b = 5537 ∨ b = 5538 ∨ b = 5539 ∨ b = 5540 ∨ b = 5541 ∨ b = 5542 ∨ b = 5543 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5530
  · exact block_5531
  · exact block_5532
  · exact block_5533
  · exact block_5534
  · exact block_5535
  · exact block_5536
  · exact block_5537
  · exact block_5538
  · exact block_5539
  · exact block_5540
  · exact block_5541
  · exact block_5542
  · exact block_5543

end BFAsymptotic.ExactNode.CachedNode22
