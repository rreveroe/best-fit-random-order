import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4662 : block 4662 = true := by decide +kernel
private theorem block_4663 : block 4663 = true := by decide +kernel
private theorem block_4664 : block 4664 = true := by decide +kernel
private theorem block_4665 : block 4665 = true := by decide +kernel
private theorem block_4666 : block 4666 = true := by decide +kernel
private theorem block_4667 : block 4667 = true := by decide +kernel
private theorem block_4668 : block 4668 = true := by decide +kernel
private theorem block_4669 : block 4669 = true := by decide +kernel
private theorem block_4670 : block 4670 = true := by decide +kernel
private theorem block_4671 : block 4671 = true := by decide +kernel
private theorem block_4672 : block 4672 = true := by decide +kernel
private theorem block_4673 : block 4673 = true := by decide +kernel
private theorem block_4674 : block 4674 = true := by decide +kernel
private theorem block_4675 : block 4675 = true := by decide +kernel

theorem checked_S333 (b : ℕ) (hl : 4662 ≤ b) (hh : b < 4676) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4662 ∨ b = 4663 ∨ b = 4664 ∨ b = 4665 ∨ b = 4666 ∨ b = 4667 ∨ b = 4668 ∨ b = 4669 ∨ b = 4670 ∨ b = 4671 ∨ b = 4672 ∨ b = 4673 ∨ b = 4674 ∨ b = 4675 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4662
  · exact block_4663
  · exact block_4664
  · exact block_4665
  · exact block_4666
  · exact block_4667
  · exact block_4668
  · exact block_4669
  · exact block_4670
  · exact block_4671
  · exact block_4672
  · exact block_4673
  · exact block_4674
  · exact block_4675

end BFAsymptotic.ExactNode.CachedNode22
