import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6664 : block 6664 = true := by decide +kernel
private theorem block_6665 : block 6665 = true := by decide +kernel
private theorem block_6666 : block 6666 = true := by decide +kernel
private theorem block_6667 : block 6667 = true := by decide +kernel
private theorem block_6668 : block 6668 = true := by decide +kernel
private theorem block_6669 : block 6669 = true := by decide +kernel
private theorem block_6670 : block 6670 = true := by decide +kernel
private theorem block_6671 : block 6671 = true := by decide +kernel
private theorem block_6672 : block 6672 = true := by decide +kernel
private theorem block_6673 : block 6673 = true := by decide +kernel
private theorem block_6674 : block 6674 = true := by decide +kernel
private theorem block_6675 : block 6675 = true := by decide +kernel
private theorem block_6676 : block 6676 = true := by decide +kernel
private theorem block_6677 : block 6677 = true := by decide +kernel

theorem checked_S476 (b : ℕ) (hl : 6664 ≤ b) (hh : b < 6678) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6664 ∨ b = 6665 ∨ b = 6666 ∨ b = 6667 ∨ b = 6668 ∨ b = 6669 ∨ b = 6670 ∨ b = 6671 ∨ b = 6672 ∨ b = 6673 ∨ b = 6674 ∨ b = 6675 ∨ b = 6676 ∨ b = 6677 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6664
  · exact block_6665
  · exact block_6666
  · exact block_6667
  · exact block_6668
  · exact block_6669
  · exact block_6670
  · exact block_6671
  · exact block_6672
  · exact block_6673
  · exact block_6674
  · exact block_6675
  · exact block_6676
  · exact block_6677

end BFAsymptotic.ExactNode.CachedNode22
