import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5880 : block 5880 = true := by decide +kernel
private theorem block_5881 : block 5881 = true := by decide +kernel
private theorem block_5882 : block 5882 = true := by decide +kernel
private theorem block_5883 : block 5883 = true := by decide +kernel
private theorem block_5884 : block 5884 = true := by decide +kernel
private theorem block_5885 : block 5885 = true := by decide +kernel
private theorem block_5886 : block 5886 = true := by decide +kernel
private theorem block_5887 : block 5887 = true := by decide +kernel
private theorem block_5888 : block 5888 = true := by decide +kernel
private theorem block_5889 : block 5889 = true := by decide +kernel
private theorem block_5890 : block 5890 = true := by decide +kernel
private theorem block_5891 : block 5891 = true := by decide +kernel
private theorem block_5892 : block 5892 = true := by decide +kernel
private theorem block_5893 : block 5893 = true := by decide +kernel

theorem checked_S420 (b : ℕ) (hl : 5880 ≤ b) (hh : b < 5894) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5880 ∨ b = 5881 ∨ b = 5882 ∨ b = 5883 ∨ b = 5884 ∨ b = 5885 ∨ b = 5886 ∨ b = 5887 ∨ b = 5888 ∨ b = 5889 ∨ b = 5890 ∨ b = 5891 ∨ b = 5892 ∨ b = 5893 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5880
  · exact block_5881
  · exact block_5882
  · exact block_5883
  · exact block_5884
  · exact block_5885
  · exact block_5886
  · exact block_5887
  · exact block_5888
  · exact block_5889
  · exact block_5890
  · exact block_5891
  · exact block_5892
  · exact block_5893

end BFAsymptotic.ExactNode.CachedNode22
