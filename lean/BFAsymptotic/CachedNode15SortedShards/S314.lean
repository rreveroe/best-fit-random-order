import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2198 : block 2198 = true := by decide +kernel
private theorem block_2199 : block 2199 = true := by decide +kernel
private theorem block_2200 : block 2200 = true := by decide +kernel
private theorem block_2201 : block 2201 = true := by decide +kernel
private theorem block_2202 : block 2202 = true := by decide +kernel
private theorem block_2203 : block 2203 = true := by decide +kernel
private theorem block_2204 : block 2204 = true := by decide +kernel

theorem checked_S314 (b : ℕ) (hl : 2198 ≤ b) (hh : b < 2205) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2198 ∨ b = 2199 ∨ b = 2200 ∨ b = 2201 ∨ b = 2202 ∨ b = 2203 ∨ b = 2204 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2198
  · exact block_2199
  · exact block_2200
  · exact block_2201
  · exact block_2202
  · exact block_2203
  · exact block_2204

end BFAsymptotic.ExactNode.CachedNode15Sorted
