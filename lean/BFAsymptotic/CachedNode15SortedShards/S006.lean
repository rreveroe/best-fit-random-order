import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_42 : block 42 = true := by decide +kernel
private theorem block_43 : block 43 = true := by decide +kernel
private theorem block_44 : block 44 = true := by decide +kernel
private theorem block_45 : block 45 = true := by decide +kernel
private theorem block_46 : block 46 = true := by decide +kernel
private theorem block_47 : block 47 = true := by decide +kernel
private theorem block_48 : block 48 = true := by decide +kernel

theorem checked_S006 (b : ℕ) (hl : 42 ≤ b) (hh : b < 49) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 42 ∨ b = 43 ∨ b = 44 ∨ b = 45 ∨ b = 46 ∨ b = 47 ∨ b = 48 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48

end BFAsymptotic.ExactNode.CachedNode15Sorted
