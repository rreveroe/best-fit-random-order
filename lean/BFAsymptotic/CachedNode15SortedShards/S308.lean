import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2156 : block 2156 = true := by decide +kernel
private theorem block_2157 : block 2157 = true := by decide +kernel
private theorem block_2158 : block 2158 = true := by decide +kernel
private theorem block_2159 : block 2159 = true := by decide +kernel
private theorem block_2160 : block 2160 = true := by decide +kernel
private theorem block_2161 : block 2161 = true := by decide +kernel
private theorem block_2162 : block 2162 = true := by decide +kernel

theorem checked_S308 (b : ℕ) (hl : 2156 ≤ b) (hh : b < 2163) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2156 ∨ b = 2157 ∨ b = 2158 ∨ b = 2159 ∨ b = 2160 ∨ b = 2161 ∨ b = 2162 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2156
  · exact block_2157
  · exact block_2158
  · exact block_2159
  · exact block_2160
  · exact block_2161
  · exact block_2162

end BFAsymptotic.ExactNode.CachedNode15Sorted
