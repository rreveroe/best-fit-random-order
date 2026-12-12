import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_930 : block 930 = true := by decide +kernel
private theorem block_931 : block 931 = true := by decide +kernel
private theorem block_932 : block 932 = true := by decide +kernel
private theorem block_933 : block 933 = true := by decide +kernel
private theorem block_934 : block 934 = true := by decide +kernel
private theorem block_935 : block 935 = true := by decide +kernel
private theorem block_936 : block 936 = true := by decide +kernel
private theorem block_937 : block 937 = true := by decide +kernel
private theorem block_938 : block 938 = true := by decide +kernel
private theorem block_939 : block 939 = true := by decide +kernel

theorem checked_S093 (b : ℕ) (hl : 930 ≤ b) (hh : b < 940) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 930 ∨ b = 931 ∨ b = 932 ∨ b = 933 ∨ b = 934 ∨ b = 935 ∨ b = 936 ∨ b = 937 ∨ b = 938 ∨ b = 939 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_930
  · exact block_931
  · exact block_932
  · exact block_933
  · exact block_934
  · exact block_935
  · exact block_936
  · exact block_937
  · exact block_938
  · exact block_939

end BFAsymptotic.ExactNode.CachedNode11
