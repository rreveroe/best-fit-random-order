import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_824 : block 824 = true := by decide +kernel
private theorem block_825 : block 825 = true := by decide +kernel
private theorem block_826 : block 826 = true := by decide +kernel
private theorem block_827 : block 827 = true := by decide +kernel
private theorem block_828 : block 828 = true := by decide +kernel
private theorem block_829 : block 829 = true := by decide +kernel
private theorem block_830 : block 830 = true := by decide +kernel
private theorem block_831 : block 831 = true := by decide +kernel

theorem checked_S103 (b : ℕ) (hl : 824 ≤ b) (hh : b < 832) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 824 ∨ b = 825 ∨ b = 826 ∨ b = 827 ∨ b = 828 ∨ b = 829 ∨ b = 830 ∨ b = 831 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_824
  · exact block_825
  · exact block_826
  · exact block_827
  · exact block_828
  · exact block_829
  · exact block_830
  · exact block_831

end BFAsymptotic.ExactNode.CachedNode10
