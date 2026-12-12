import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1806 : block 1806 = true := by decide +kernel
private theorem block_1807 : block 1807 = true := by decide +kernel
private theorem block_1808 : block 1808 = true := by decide +kernel
private theorem block_1809 : block 1809 = true := by decide +kernel
private theorem block_1810 : block 1810 = true := by decide +kernel
private theorem block_1811 : block 1811 = true := by decide +kernel
private theorem block_1812 : block 1812 = true := by decide +kernel

theorem checked_S258 (b : ℕ) (hl : 1806 ≤ b) (hh : b < 1813) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1806 ∨ b = 1807 ∨ b = 1808 ∨ b = 1809 ∨ b = 1810 ∨ b = 1811 ∨ b = 1812 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1806
  · exact block_1807
  · exact block_1808
  · exact block_1809
  · exact block_1810
  · exact block_1811
  · exact block_1812

end BFAsymptotic.ExactNode.CachedNode15Sorted
