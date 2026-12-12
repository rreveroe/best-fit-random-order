import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_3537 : block 3537 = true := by decide +kernel
private theorem block_3538 : block 3538 = true := by decide +kernel
private theorem block_3539 : block 3539 = true := by decide +kernel
private theorem block_3540 : block 3540 = true := by decide +kernel
private theorem block_3541 : block 3541 = true := by decide +kernel

theorem checked_S252 (b : ℕ) (hl : 3528 ≤ b) (hh : b < 3542) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3528 ∨ b = 3529 ∨ b = 3530 ∨ b = 3531 ∨ b = 3532 ∨ b = 3533 ∨ b = 3534 ∨ b = 3535 ∨ b = 3536 ∨ b = 3537 ∨ b = 3538 ∨ b = 3539 ∨ b = 3540 ∨ b = 3541 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3528
  · exact block_3529
  · exact block_3530
  · exact block_3531
  · exact block_3532
  · exact block_3533
  · exact block_3534
  · exact block_3535
  · exact block_3536
  · exact block_3537
  · exact block_3538
  · exact block_3539
  · exact block_3540
  · exact block_3541

end BFAsymptotic.ExactNode.CachedNode22
