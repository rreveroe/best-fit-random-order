import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_828 : block 828 = true := by decide +kernel
private theorem block_829 : block 829 = true := by decide +kernel
private theorem block_830 : block 830 = true := by decide +kernel
private theorem block_831 : block 831 = true := by decide +kernel
private theorem block_832 : block 832 = true := by decide +kernel
private theorem block_833 : block 833 = true := by decide +kernel
private theorem block_834 : block 834 = true := by decide +kernel
private theorem block_835 : block 835 = true := by decide +kernel
private theorem block_836 : block 836 = true := by decide +kernel

theorem checked_S092 (b : ℕ) (hl : 828 ≤ b) (hh : b < 837) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 828 ∨ b = 829 ∨ b = 830 ∨ b = 831 ∨ b = 832 ∨ b = 833 ∨ b = 834 ∨ b = 835 ∨ b = 836 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_828
  · exact block_829
  · exact block_830
  · exact block_831
  · exact block_832
  · exact block_833
  · exact block_834
  · exact block_835
  · exact block_836

end BFAsymptotic.ExactNode.CachedNode16
