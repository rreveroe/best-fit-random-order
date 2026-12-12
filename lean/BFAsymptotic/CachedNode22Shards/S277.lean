import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3878 : block 3878 = true := by decide +kernel
private theorem block_3879 : block 3879 = true := by decide +kernel
private theorem block_3880 : block 3880 = true := by decide +kernel
private theorem block_3881 : block 3881 = true := by decide +kernel
private theorem block_3882 : block 3882 = true := by decide +kernel
private theorem block_3883 : block 3883 = true := by decide +kernel
private theorem block_3884 : block 3884 = true := by decide +kernel
private theorem block_3885 : block 3885 = true := by decide +kernel
private theorem block_3886 : block 3886 = true := by decide +kernel
private theorem block_3887 : block 3887 = true := by decide +kernel
private theorem block_3888 : block 3888 = true := by decide +kernel
private theorem block_3889 : block 3889 = true := by decide +kernel
private theorem block_3890 : block 3890 = true := by decide +kernel
private theorem block_3891 : block 3891 = true := by decide +kernel

theorem checked_S277 (b : ℕ) (hl : 3878 ≤ b) (hh : b < 3892) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3878 ∨ b = 3879 ∨ b = 3880 ∨ b = 3881 ∨ b = 3882 ∨ b = 3883 ∨ b = 3884 ∨ b = 3885 ∨ b = 3886 ∨ b = 3887 ∨ b = 3888 ∨ b = 3889 ∨ b = 3890 ∨ b = 3891 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3878
  · exact block_3879
  · exact block_3880
  · exact block_3881
  · exact block_3882
  · exact block_3883
  · exact block_3884
  · exact block_3885
  · exact block_3886
  · exact block_3887
  · exact block_3888
  · exact block_3889
  · exact block_3890
  · exact block_3891

end BFAsymptotic.ExactNode.CachedNode22
