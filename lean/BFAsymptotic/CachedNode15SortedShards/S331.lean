import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2317 : block 2317 = true := by decide +kernel
private theorem block_2318 : block 2318 = true := by decide +kernel
private theorem block_2319 : block 2319 = true := by decide +kernel
private theorem block_2320 : block 2320 = true := by decide +kernel
private theorem block_2321 : block 2321 = true := by decide +kernel
private theorem block_2322 : block 2322 = true := by decide +kernel
private theorem block_2323 : block 2323 = true := by decide +kernel

theorem checked_S331 (b : ℕ) (hl : 2317 ≤ b) (hh : b < 2324) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2317 ∨ b = 2318 ∨ b = 2319 ∨ b = 2320 ∨ b = 2321 ∨ b = 2322 ∨ b = 2323 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2317
  · exact block_2318
  · exact block_2319
  · exact block_2320
  · exact block_2321
  · exact block_2322
  · exact block_2323

end BFAsymptotic.ExactNode.CachedNode15Sorted
