import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4536 : block 4536 = true := by decide +kernel
private theorem block_4537 : block 4537 = true := by decide +kernel
private theorem block_4538 : block 4538 = true := by decide +kernel
private theorem block_4539 : block 4539 = true := by decide +kernel
private theorem block_4540 : block 4540 = true := by decide +kernel
private theorem block_4541 : block 4541 = true := by decide +kernel
private theorem block_4542 : block 4542 = true := by decide +kernel
private theorem block_4543 : block 4543 = true := by decide +kernel
private theorem block_4544 : block 4544 = true := by decide +kernel
private theorem block_4545 : block 4545 = true := by decide +kernel
private theorem block_4546 : block 4546 = true := by decide +kernel
private theorem block_4547 : block 4547 = true := by decide +kernel
private theorem block_4548 : block 4548 = true := by decide +kernel
private theorem block_4549 : block 4549 = true := by decide +kernel

theorem checked_S324 (b : ℕ) (hl : 4536 ≤ b) (hh : b < 4550) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4536 ∨ b = 4537 ∨ b = 4538 ∨ b = 4539 ∨ b = 4540 ∨ b = 4541 ∨ b = 4542 ∨ b = 4543 ∨ b = 4544 ∨ b = 4545 ∨ b = 4546 ∨ b = 4547 ∨ b = 4548 ∨ b = 4549 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4536
  · exact block_4537
  · exact block_4538
  · exact block_4539
  · exact block_4540
  · exact block_4541
  · exact block_4542
  · exact block_4543
  · exact block_4544
  · exact block_4545
  · exact block_4546
  · exact block_4547
  · exact block_4548
  · exact block_4549

end BFAsymptotic.ExactNode.CachedNode22
