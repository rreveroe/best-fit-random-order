import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4886 : block 4886 = true := by decide +kernel
private theorem block_4887 : block 4887 = true := by decide +kernel
private theorem block_4888 : block 4888 = true := by decide +kernel
private theorem block_4889 : block 4889 = true := by decide +kernel
private theorem block_4890 : block 4890 = true := by decide +kernel
private theorem block_4891 : block 4891 = true := by decide +kernel
private theorem block_4892 : block 4892 = true := by decide +kernel
private theorem block_4893 : block 4893 = true := by decide +kernel
private theorem block_4894 : block 4894 = true := by decide +kernel
private theorem block_4895 : block 4895 = true := by decide +kernel
private theorem block_4896 : block 4896 = true := by decide +kernel
private theorem block_4897 : block 4897 = true := by decide +kernel
private theorem block_4898 : block 4898 = true := by decide +kernel
private theorem block_4899 : block 4899 = true := by decide +kernel

theorem checked_S349 (b : ℕ) (hl : 4886 ≤ b) (hh : b < 4900) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4886 ∨ b = 4887 ∨ b = 4888 ∨ b = 4889 ∨ b = 4890 ∨ b = 4891 ∨ b = 4892 ∨ b = 4893 ∨ b = 4894 ∨ b = 4895 ∨ b = 4896 ∨ b = 4897 ∨ b = 4898 ∨ b = 4899 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4886
  · exact block_4887
  · exact block_4888
  · exact block_4889
  · exact block_4890
  · exact block_4891
  · exact block_4892
  · exact block_4893
  · exact block_4894
  · exact block_4895
  · exact block_4896
  · exact block_4897
  · exact block_4898
  · exact block_4899

end BFAsymptotic.ExactNode.CachedNode22
