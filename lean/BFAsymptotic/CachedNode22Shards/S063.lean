import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_882 : block 882 = true := by decide +kernel
private theorem block_883 : block 883 = true := by decide +kernel
private theorem block_884 : block 884 = true := by decide +kernel
private theorem block_885 : block 885 = true := by decide +kernel
private theorem block_886 : block 886 = true := by decide +kernel
private theorem block_887 : block 887 = true := by decide +kernel
private theorem block_888 : block 888 = true := by decide +kernel
private theorem block_889 : block 889 = true := by decide +kernel
private theorem block_890 : block 890 = true := by decide +kernel
private theorem block_891 : block 891 = true := by decide +kernel
private theorem block_892 : block 892 = true := by decide +kernel
private theorem block_893 : block 893 = true := by decide +kernel
private theorem block_894 : block 894 = true := by decide +kernel
private theorem block_895 : block 895 = true := by decide +kernel

theorem checked_S063 (b : ℕ) (hl : 882 ≤ b) (hh : b < 896) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 882 ∨ b = 883 ∨ b = 884 ∨ b = 885 ∨ b = 886 ∨ b = 887 ∨ b = 888 ∨ b = 889 ∨ b = 890 ∨ b = 891 ∨ b = 892 ∨ b = 893 ∨ b = 894 ∨ b = 895 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_882
  · exact block_883
  · exact block_884
  · exact block_885
  · exact block_886
  · exact block_887
  · exact block_888
  · exact block_889
  · exact block_890
  · exact block_891
  · exact block_892
  · exact block_893
  · exact block_894
  · exact block_895

end BFAsymptotic.ExactNode.CachedNode22
