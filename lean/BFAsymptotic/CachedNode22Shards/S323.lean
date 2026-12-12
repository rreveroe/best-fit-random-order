import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4522 : block 4522 = true := by decide +kernel
private theorem block_4523 : block 4523 = true := by decide +kernel
private theorem block_4524 : block 4524 = true := by decide +kernel
private theorem block_4525 : block 4525 = true := by decide +kernel
private theorem block_4526 : block 4526 = true := by decide +kernel
private theorem block_4527 : block 4527 = true := by decide +kernel
private theorem block_4528 : block 4528 = true := by decide +kernel
private theorem block_4529 : block 4529 = true := by decide +kernel
private theorem block_4530 : block 4530 = true := by decide +kernel
private theorem block_4531 : block 4531 = true := by decide +kernel
private theorem block_4532 : block 4532 = true := by decide +kernel
private theorem block_4533 : block 4533 = true := by decide +kernel
private theorem block_4534 : block 4534 = true := by decide +kernel
private theorem block_4535 : block 4535 = true := by decide +kernel

theorem checked_S323 (b : ℕ) (hl : 4522 ≤ b) (hh : b < 4536) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4522 ∨ b = 4523 ∨ b = 4524 ∨ b = 4525 ∨ b = 4526 ∨ b = 4527 ∨ b = 4528 ∨ b = 4529 ∨ b = 4530 ∨ b = 4531 ∨ b = 4532 ∨ b = 4533 ∨ b = 4534 ∨ b = 4535 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4522
  · exact block_4523
  · exact block_4524
  · exact block_4525
  · exact block_4526
  · exact block_4527
  · exact block_4528
  · exact block_4529
  · exact block_4530
  · exact block_4531
  · exact block_4532
  · exact block_4533
  · exact block_4534
  · exact block_4535

end BFAsymptotic.ExactNode.CachedNode22
