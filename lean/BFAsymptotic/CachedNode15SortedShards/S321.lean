import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2247 : block 2247 = true := by decide +kernel
private theorem block_2248 : block 2248 = true := by decide +kernel
private theorem block_2249 : block 2249 = true := by decide +kernel
private theorem block_2250 : block 2250 = true := by decide +kernel
private theorem block_2251 : block 2251 = true := by decide +kernel
private theorem block_2252 : block 2252 = true := by decide +kernel
private theorem block_2253 : block 2253 = true := by decide +kernel

theorem checked_S321 (b : ℕ) (hl : 2247 ≤ b) (hh : b < 2254) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2247 ∨ b = 2248 ∨ b = 2249 ∨ b = 2250 ∨ b = 2251 ∨ b = 2252 ∨ b = 2253 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2247
  · exact block_2248
  · exact block_2249
  · exact block_2250
  · exact block_2251
  · exact block_2252
  · exact block_2253

end BFAsymptotic.ExactNode.CachedNode15Sorted
