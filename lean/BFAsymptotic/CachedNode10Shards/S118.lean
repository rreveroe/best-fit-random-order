import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_944 : block 944 = true := by decide +kernel
private theorem block_945 : block 945 = true := by decide +kernel
private theorem block_946 : block 946 = true := by decide +kernel
private theorem block_947 : block 947 = true := by decide +kernel
private theorem block_948 : block 948 = true := by decide +kernel
private theorem block_949 : block 949 = true := by decide +kernel
private theorem block_950 : block 950 = true := by decide +kernel
private theorem block_951 : block 951 = true := by decide +kernel

theorem checked_S118 (b : ℕ) (hl : 944 ≤ b) (hh : b < 952) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 944 ∨ b = 945 ∨ b = 946 ∨ b = 947 ∨ b = 948 ∨ b = 949 ∨ b = 950 ∨ b = 951 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_944
  · exact block_945
  · exact block_946
  · exact block_947
  · exact block_948
  · exact block_949
  · exact block_950
  · exact block_951

end BFAsymptotic.ExactNode.CachedNode10
