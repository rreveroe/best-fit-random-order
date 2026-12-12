import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_940 : block 940 = true := by decide +kernel
private theorem block_941 : block 941 = true := by decide +kernel
private theorem block_942 : block 942 = true := by decide +kernel
private theorem block_943 : block 943 = true := by decide +kernel
private theorem block_944 : block 944 = true := by decide +kernel
private theorem block_945 : block 945 = true := by decide +kernel
private theorem block_946 : block 946 = true := by decide +kernel
private theorem block_947 : block 947 = true := by decide +kernel
private theorem block_948 : block 948 = true := by decide +kernel
private theorem block_949 : block 949 = true := by decide +kernel

theorem checked_S094 (b : ℕ) (hl : 940 ≤ b) (hh : b < 950) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 940 ∨ b = 941 ∨ b = 942 ∨ b = 943 ∨ b = 944 ∨ b = 945 ∨ b = 946 ∨ b = 947 ∨ b = 948 ∨ b = 949 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_940
  · exact block_941
  · exact block_942
  · exact block_943
  · exact block_944
  · exact block_945
  · exact block_946
  · exact block_947
  · exact block_948
  · exact block_949

end BFAsymptotic.ExactNode.CachedNode12
