import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_889 : block 889 = true := by decide +kernel
private theorem block_890 : block 890 = true := by decide +kernel
private theorem block_891 : block 891 = true := by decide +kernel
private theorem block_892 : block 892 = true := by decide +kernel
private theorem block_893 : block 893 = true := by decide +kernel
private theorem block_894 : block 894 = true := by decide +kernel
private theorem block_895 : block 895 = true := by decide +kernel

theorem checked_S127 (b : ℕ) (hl : 889 ≤ b) (hh : b < 896) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 889 ∨ b = 890 ∨ b = 891 ∨ b = 892 ∨ b = 893 ∨ b = 894 ∨ b = 895 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_889
  · exact block_890
  · exact block_891
  · exact block_892
  · exact block_893
  · exact block_894
  · exact block_895

end BFAsymptotic.ExactNode.CachedNode15Sorted
