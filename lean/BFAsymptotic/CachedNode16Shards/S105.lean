import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_945 : block 945 = true := by decide +kernel
private theorem block_946 : block 946 = true := by decide +kernel
private theorem block_947 : block 947 = true := by decide +kernel
private theorem block_948 : block 948 = true := by decide +kernel
private theorem block_949 : block 949 = true := by decide +kernel
private theorem block_950 : block 950 = true := by decide +kernel
private theorem block_951 : block 951 = true := by decide +kernel
private theorem block_952 : block 952 = true := by decide +kernel
private theorem block_953 : block 953 = true := by decide +kernel

theorem checked_S105 (b : ℕ) (hl : 945 ≤ b) (hh : b < 954) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 945 ∨ b = 946 ∨ b = 947 ∨ b = 948 ∨ b = 949 ∨ b = 950 ∨ b = 951 ∨ b = 952 ∨ b = 953 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_945
  · exact block_946
  · exact block_947
  · exact block_948
  · exact block_949
  · exact block_950
  · exact block_951
  · exact block_952
  · exact block_953

end BFAsymptotic.ExactNode.CachedNode16
