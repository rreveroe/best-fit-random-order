import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_927 : block 927 = true := by decide +kernel
private theorem block_928 : block 928 = true := by decide +kernel
private theorem block_929 : block 929 = true := by decide +kernel
private theorem block_930 : block 930 = true := by decide +kernel
private theorem block_931 : block 931 = true := by decide +kernel
private theorem block_932 : block 932 = true := by decide +kernel
private theorem block_933 : block 933 = true := by decide +kernel
private theorem block_934 : block 934 = true := by decide +kernel
private theorem block_935 : block 935 = true := by decide +kernel

theorem checked_S103 (b : ℕ) (hl : 927 ≤ b) (hh : b < 936) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 927 ∨ b = 928 ∨ b = 929 ∨ b = 930 ∨ b = 931 ∨ b = 932 ∨ b = 933 ∨ b = 934 ∨ b = 935 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_927
  · exact block_928
  · exact block_929
  · exact block_930
  · exact block_931
  · exact block_932
  · exact block_933
  · exact block_934
  · exact block_935

end BFAsymptotic.ExactNode.CachedNode16
