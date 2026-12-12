import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_820 : block 820 = true := by decide +kernel
private theorem block_821 : block 821 = true := by decide +kernel
private theorem block_822 : block 822 = true := by decide +kernel
private theorem block_823 : block 823 = true := by decide +kernel
private theorem block_824 : block 824 = true := by decide +kernel
private theorem block_825 : block 825 = true := by decide +kernel
private theorem block_826 : block 826 = true := by decide +kernel
private theorem block_827 : block 827 = true := by decide +kernel
private theorem block_828 : block 828 = true := by decide +kernel
private theorem block_829 : block 829 = true := by decide +kernel

theorem checked_S082 (b : ℕ) (hl : 820 ≤ b) (hh : b < 830) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 820 ∨ b = 821 ∨ b = 822 ∨ b = 823 ∨ b = 824 ∨ b = 825 ∨ b = 826 ∨ b = 827 ∨ b = 828 ∨ b = 829 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_820
  · exact block_821
  · exact block_822
  · exact block_823
  · exact block_824
  · exact block_825
  · exact block_826
  · exact block_827
  · exact block_828
  · exact block_829

end BFAsymptotic.ExactNode.CachedNode12
