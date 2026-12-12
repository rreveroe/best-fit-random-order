import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_826 : block 826 = true := by decide +kernel
private theorem block_827 : block 827 = true := by decide +kernel
private theorem block_828 : block 828 = true := by decide +kernel
private theorem block_829 : block 829 = true := by decide +kernel
private theorem block_830 : block 830 = true := by decide +kernel
private theorem block_831 : block 831 = true := by decide +kernel
private theorem block_832 : block 832 = true := by decide +kernel

theorem checked_S118 (b : ℕ) (hl : 826 ≤ b) (hh : b < 833) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 826 ∨ b = 827 ∨ b = 828 ∨ b = 829 ∨ b = 830 ∨ b = 831 ∨ b = 832 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_826
  · exact block_827
  · exact block_828
  · exact block_829
  · exact block_830
  · exact block_831
  · exact block_832

end BFAsymptotic.ExactNode.CachedNode15Sorted
