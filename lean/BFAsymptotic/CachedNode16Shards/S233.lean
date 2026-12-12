import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2097 : block 2097 = true := by decide +kernel
private theorem block_2098 : block 2098 = true := by decide +kernel
private theorem block_2099 : block 2099 = true := by decide +kernel
private theorem block_2100 : block 2100 = true := by decide +kernel
private theorem block_2101 : block 2101 = true := by decide +kernel
private theorem block_2102 : block 2102 = true := by decide +kernel
private theorem block_2103 : block 2103 = true := by decide +kernel
private theorem block_2104 : block 2104 = true := by decide +kernel
private theorem block_2105 : block 2105 = true := by decide +kernel

theorem checked_S233 (b : ℕ) (hl : 2097 ≤ b) (hh : b < 2106) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2097 ∨ b = 2098 ∨ b = 2099 ∨ b = 2100 ∨ b = 2101 ∨ b = 2102 ∨ b = 2103 ∨ b = 2104 ∨ b = 2105 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2097
  · exact block_2098
  · exact block_2099
  · exact block_2100
  · exact block_2101
  · exact block_2102
  · exact block_2103
  · exact block_2104
  · exact block_2105

end BFAsymptotic.ExactNode.CachedNode16
