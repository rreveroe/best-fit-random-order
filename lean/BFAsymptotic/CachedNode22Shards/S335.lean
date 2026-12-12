import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4690 : block 4690 = true := by decide +kernel
private theorem block_4691 : block 4691 = true := by decide +kernel
private theorem block_4692 : block 4692 = true := by decide +kernel
private theorem block_4693 : block 4693 = true := by decide +kernel
private theorem block_4694 : block 4694 = true := by decide +kernel
private theorem block_4695 : block 4695 = true := by decide +kernel
private theorem block_4696 : block 4696 = true := by decide +kernel
private theorem block_4697 : block 4697 = true := by decide +kernel
private theorem block_4698 : block 4698 = true := by decide +kernel
private theorem block_4699 : block 4699 = true := by decide +kernel
private theorem block_4700 : block 4700 = true := by decide +kernel
private theorem block_4701 : block 4701 = true := by decide +kernel
private theorem block_4702 : block 4702 = true := by decide +kernel
private theorem block_4703 : block 4703 = true := by decide +kernel

theorem checked_S335 (b : ℕ) (hl : 4690 ≤ b) (hh : b < 4704) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4690 ∨ b = 4691 ∨ b = 4692 ∨ b = 4693 ∨ b = 4694 ∨ b = 4695 ∨ b = 4696 ∨ b = 4697 ∨ b = 4698 ∨ b = 4699 ∨ b = 4700 ∨ b = 4701 ∨ b = 4702 ∨ b = 4703 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4690
  · exact block_4691
  · exact block_4692
  · exact block_4693
  · exact block_4694
  · exact block_4695
  · exact block_4696
  · exact block_4697
  · exact block_4698
  · exact block_4699
  · exact block_4700
  · exact block_4701
  · exact block_4702
  · exact block_4703

end BFAsymptotic.ExactNode.CachedNode22
