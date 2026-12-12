import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2324 : block 2324 = true := by decide +kernel
private theorem block_2325 : block 2325 = true := by decide +kernel
private theorem block_2326 : block 2326 = true := by decide +kernel
private theorem block_2327 : block 2327 = true := by decide +kernel
private theorem block_2328 : block 2328 = true := by decide +kernel
private theorem block_2329 : block 2329 = true := by decide +kernel
private theorem block_2330 : block 2330 = true := by decide +kernel

theorem checked_S332 (b : ℕ) (hl : 2324 ≤ b) (hh : b < 2331) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2324 ∨ b = 2325 ∨ b = 2326 ∨ b = 2327 ∨ b = 2328 ∨ b = 2329 ∨ b = 2330 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2324
  · exact block_2325
  · exact block_2326
  · exact block_2327
  · exact block_2328
  · exact block_2329
  · exact block_2330

end BFAsymptotic.ExactNode.CachedNode15Sorted
