import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_21 : block 21 = true := by decide +kernel
private theorem block_22 : block 22 = true := by decide +kernel
private theorem block_23 : block 23 = true := by decide +kernel
private theorem block_24 : block 24 = true := by decide +kernel
private theorem block_25 : block 25 = true := by decide +kernel
private theorem block_26 : block 26 = true := by decide +kernel
private theorem block_27 : block 27 = true := by decide +kernel

theorem checked_S003 (b : ℕ) (hl : 21 ≤ b) (hh : b < 28) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27

end BFAsymptotic.ExactNode.CachedNode15Sorted
