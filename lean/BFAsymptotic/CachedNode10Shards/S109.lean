import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_872 : block 872 = true := by decide +kernel
private theorem block_873 : block 873 = true := by decide +kernel
private theorem block_874 : block 874 = true := by decide +kernel
private theorem block_875 : block 875 = true := by decide +kernel
private theorem block_876 : block 876 = true := by decide +kernel
private theorem block_877 : block 877 = true := by decide +kernel
private theorem block_878 : block 878 = true := by decide +kernel
private theorem block_879 : block 879 = true := by decide +kernel

theorem checked_S109 (b : ℕ) (hl : 872 ≤ b) (hh : b < 880) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 872 ∨ b = 873 ∨ b = 874 ∨ b = 875 ∨ b = 876 ∨ b = 877 ∨ b = 878 ∨ b = 879 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_872
  · exact block_873
  · exact block_874
  · exact block_875
  · exact block_876
  · exact block_877
  · exact block_878
  · exact block_879

end BFAsymptotic.ExactNode.CachedNode10
