import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3528 : block 3528 = true := by decide +kernel
private theorem block_3529 : block 3529 = true := by decide +kernel
private theorem block_3530 : block 3530 = true := by decide +kernel
private theorem block_3531 : block 3531 = true := by decide +kernel
private theorem block_3532 : block 3532 = true := by decide +kernel
private theorem block_3533 : block 3533 = true := by decide +kernel
private theorem block_3534 : block 3534 = true := by decide +kernel
private theorem block_3535 : block 3535 = true := by decide +kernel
private theorem block_3536 : block 3536 = true := by decide +kernel

theorem checked_S392 (b : ℕ) (hl : 3528 ≤ b) (hh : b < 3537) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3528 ∨ b = 3529 ∨ b = 3530 ∨ b = 3531 ∨ b = 3532 ∨ b = 3533 ∨ b = 3534 ∨ b = 3535 ∨ b = 3536 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3528
  · exact block_3529
  · exact block_3530
  · exact block_3531
  · exact block_3532
  · exact block_3533
  · exact block_3534
  · exact block_3535
  · exact block_3536

end BFAsymptotic.ExactNode.CachedNode16
