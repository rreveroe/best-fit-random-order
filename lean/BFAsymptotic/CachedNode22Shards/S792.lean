import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11088 : block 11088 = true := by decide +kernel
private theorem block_11089 : block 11089 = true := by decide +kernel
private theorem block_11090 : block 11090 = true := by decide +kernel
private theorem block_11091 : block 11091 = true := by decide +kernel
private theorem block_11092 : block 11092 = true := by decide +kernel
private theorem block_11093 : block 11093 = true := by decide +kernel
private theorem block_11094 : block 11094 = true := by decide +kernel
private theorem block_11095 : block 11095 = true := by decide +kernel
private theorem block_11096 : block 11096 = true := by decide +kernel
private theorem block_11097 : block 11097 = true := by decide +kernel
private theorem block_11098 : block 11098 = true := by decide +kernel
private theorem block_11099 : block 11099 = true := by decide +kernel
private theorem block_11100 : block 11100 = true := by decide +kernel
private theorem block_11101 : block 11101 = true := by decide +kernel

theorem checked_S792 (b : ℕ) (hl : 11088 ≤ b) (hh : b < 11102) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11088 ∨ b = 11089 ∨ b = 11090 ∨ b = 11091 ∨ b = 11092 ∨ b = 11093 ∨ b = 11094 ∨ b = 11095 ∨ b = 11096 ∨ b = 11097 ∨ b = 11098 ∨ b = 11099 ∨ b = 11100 ∨ b = 11101 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11088
  · exact block_11089
  · exact block_11090
  · exact block_11091
  · exact block_11092
  · exact block_11093
  · exact block_11094
  · exact block_11095
  · exact block_11096
  · exact block_11097
  · exact block_11098
  · exact block_11099
  · exact block_11100
  · exact block_11101

end BFAsymptotic.ExactNode.CachedNode22
