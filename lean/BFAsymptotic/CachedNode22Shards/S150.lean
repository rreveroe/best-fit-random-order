import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2100 : block 2100 = true := by decide +kernel
private theorem block_2101 : block 2101 = true := by decide +kernel
private theorem block_2102 : block 2102 = true := by decide +kernel
private theorem block_2103 : block 2103 = true := by decide +kernel
private theorem block_2104 : block 2104 = true := by decide +kernel
private theorem block_2105 : block 2105 = true := by decide +kernel
private theorem block_2106 : block 2106 = true := by decide +kernel
private theorem block_2107 : block 2107 = true := by decide +kernel
private theorem block_2108 : block 2108 = true := by decide +kernel
private theorem block_2109 : block 2109 = true := by decide +kernel
private theorem block_2110 : block 2110 = true := by decide +kernel
private theorem block_2111 : block 2111 = true := by decide +kernel
private theorem block_2112 : block 2112 = true := by decide +kernel
private theorem block_2113 : block 2113 = true := by decide +kernel

theorem checked_S150 (b : ℕ) (hl : 2100 ≤ b) (hh : b < 2114) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2100 ∨ b = 2101 ∨ b = 2102 ∨ b = 2103 ∨ b = 2104 ∨ b = 2105 ∨ b = 2106 ∨ b = 2107 ∨ b = 2108 ∨ b = 2109 ∨ b = 2110 ∨ b = 2111 ∨ b = 2112 ∨ b = 2113 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2100
  · exact block_2101
  · exact block_2102
  · exact block_2103
  · exact block_2104
  · exact block_2105
  · exact block_2106
  · exact block_2107
  · exact block_2108
  · exact block_2109
  · exact block_2110
  · exact block_2111
  · exact block_2112
  · exact block_2113

end BFAsymptotic.ExactNode.CachedNode22
