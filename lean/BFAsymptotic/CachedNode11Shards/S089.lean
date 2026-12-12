import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_890 : block 890 = true := by decide +kernel
private theorem block_891 : block 891 = true := by decide +kernel
private theorem block_892 : block 892 = true := by decide +kernel
private theorem block_893 : block 893 = true := by decide +kernel
private theorem block_894 : block 894 = true := by decide +kernel
private theorem block_895 : block 895 = true := by decide +kernel
private theorem block_896 : block 896 = true := by decide +kernel
private theorem block_897 : block 897 = true := by decide +kernel
private theorem block_898 : block 898 = true := by decide +kernel
private theorem block_899 : block 899 = true := by decide +kernel

theorem checked_S089 (b : ℕ) (hl : 890 ≤ b) (hh : b < 900) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 890 ∨ b = 891 ∨ b = 892 ∨ b = 893 ∨ b = 894 ∨ b = 895 ∨ b = 896 ∨ b = 897 ∨ b = 898 ∨ b = 899 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_890
  · exact block_891
  · exact block_892
  · exact block_893
  · exact block_894
  · exact block_895
  · exact block_896
  · exact block_897
  · exact block_898
  · exact block_899

end BFAsymptotic.ExactNode.CachedNode11
