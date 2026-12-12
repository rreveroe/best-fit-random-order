import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3888 : block 3888 = true := by decide +kernel
private theorem block_3889 : block 3889 = true := by decide +kernel
private theorem block_3890 : block 3890 = true := by decide +kernel
private theorem block_3891 : block 3891 = true := by decide +kernel
private theorem block_3892 : block 3892 = true := by decide +kernel
private theorem block_3893 : block 3893 = true := by decide +kernel
private theorem block_3894 : block 3894 = true := by decide +kernel
private theorem block_3895 : block 3895 = true := by decide +kernel
private theorem block_3896 : block 3896 = true := by decide +kernel

theorem checked_S432 (b : ℕ) (hl : 3888 ≤ b) (hh : b < 3897) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3888 ∨ b = 3889 ∨ b = 3890 ∨ b = 3891 ∨ b = 3892 ∨ b = 3893 ∨ b = 3894 ∨ b = 3895 ∨ b = 3896 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3888
  · exact block_3889
  · exact block_3890
  · exact block_3891
  · exact block_3892
  · exact block_3893
  · exact block_3894
  · exact block_3895
  · exact block_3896

end BFAsymptotic.ExactNode.CachedNode16
