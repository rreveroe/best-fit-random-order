import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8750 : block 8750 = true := by decide +kernel
private theorem block_8751 : block 8751 = true := by decide +kernel
private theorem block_8752 : block 8752 = true := by decide +kernel
private theorem block_8753 : block 8753 = true := by decide +kernel
private theorem block_8754 : block 8754 = true := by decide +kernel
private theorem block_8755 : block 8755 = true := by decide +kernel
private theorem block_8756 : block 8756 = true := by decide +kernel
private theorem block_8757 : block 8757 = true := by decide +kernel
private theorem block_8758 : block 8758 = true := by decide +kernel
private theorem block_8759 : block 8759 = true := by decide +kernel
private theorem block_8760 : block 8760 = true := by decide +kernel
private theorem block_8761 : block 8761 = true := by decide +kernel
private theorem block_8762 : block 8762 = true := by decide +kernel
private theorem block_8763 : block 8763 = true := by decide +kernel

theorem checked_S625 (b : ℕ) (hl : 8750 ≤ b) (hh : b < 8764) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8750 ∨ b = 8751 ∨ b = 8752 ∨ b = 8753 ∨ b = 8754 ∨ b = 8755 ∨ b = 8756 ∨ b = 8757 ∨ b = 8758 ∨ b = 8759 ∨ b = 8760 ∨ b = 8761 ∨ b = 8762 ∨ b = 8763 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8750
  · exact block_8751
  · exact block_8752
  · exact block_8753
  · exact block_8754
  · exact block_8755
  · exact block_8756
  · exact block_8757
  · exact block_8758
  · exact block_8759
  · exact block_8760
  · exact block_8761
  · exact block_8762
  · exact block_8763

end BFAsymptotic.ExactNode.CachedNode22
