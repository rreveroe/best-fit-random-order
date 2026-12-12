import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_924 : block 924 = true := by decide +kernel
private theorem block_925 : block 925 = true := by decide +kernel
private theorem block_926 : block 926 = true := by decide +kernel
private theorem block_927 : block 927 = true := by decide +kernel
private theorem block_928 : block 928 = true := by decide +kernel
private theorem block_929 : block 929 = true := by decide +kernel
private theorem block_930 : block 930 = true := by decide +kernel
private theorem block_931 : block 931 = true := by decide +kernel
private theorem block_932 : block 932 = true := by decide +kernel
private theorem block_933 : block 933 = true := by decide +kernel
private theorem block_934 : block 934 = true := by decide +kernel
private theorem block_935 : block 935 = true := by decide +kernel
private theorem block_936 : block 936 = true := by decide +kernel
private theorem block_937 : block 937 = true := by decide +kernel

theorem checked_S066 (b : ℕ) (hl : 924 ≤ b) (hh : b < 938) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 924 ∨ b = 925 ∨ b = 926 ∨ b = 927 ∨ b = 928 ∨ b = 929 ∨ b = 930 ∨ b = 931 ∨ b = 932 ∨ b = 933 ∨ b = 934 ∨ b = 935 ∨ b = 936 ∨ b = 937 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_924
  · exact block_925
  · exact block_926
  · exact block_927
  · exact block_928
  · exact block_929
  · exact block_930
  · exact block_931
  · exact block_932
  · exact block_933
  · exact block_934
  · exact block_935
  · exact block_936
  · exact block_937

end BFAsymptotic.ExactNode.CachedNode22
