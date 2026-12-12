import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4592 : block 4592 = true := by decide +kernel
private theorem block_4593 : block 4593 = true := by decide +kernel
private theorem block_4594 : block 4594 = true := by decide +kernel
private theorem block_4595 : block 4595 = true := by decide +kernel
private theorem block_4596 : block 4596 = true := by decide +kernel
private theorem block_4597 : block 4597 = true := by decide +kernel
private theorem block_4598 : block 4598 = true := by decide +kernel
private theorem block_4599 : block 4599 = true := by decide +kernel
private theorem block_4600 : block 4600 = true := by decide +kernel
private theorem block_4601 : block 4601 = true := by decide +kernel
private theorem block_4602 : block 4602 = true := by decide +kernel
private theorem block_4603 : block 4603 = true := by decide +kernel
private theorem block_4604 : block 4604 = true := by decide +kernel
private theorem block_4605 : block 4605 = true := by decide +kernel

theorem checked_S328 (b : ℕ) (hl : 4592 ≤ b) (hh : b < 4606) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4592 ∨ b = 4593 ∨ b = 4594 ∨ b = 4595 ∨ b = 4596 ∨ b = 4597 ∨ b = 4598 ∨ b = 4599 ∨ b = 4600 ∨ b = 4601 ∨ b = 4602 ∨ b = 4603 ∨ b = 4604 ∨ b = 4605 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4592
  · exact block_4593
  · exact block_4594
  · exact block_4595
  · exact block_4596
  · exact block_4597
  · exact block_4598
  · exact block_4599
  · exact block_4600
  · exact block_4601
  · exact block_4602
  · exact block_4603
  · exact block_4604
  · exact block_4605

end BFAsymptotic.ExactNode.CachedNode22
