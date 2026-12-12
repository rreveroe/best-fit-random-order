import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_63 : block 63 = true := by decide +kernel
private theorem block_64 : block 64 = true := by decide +kernel
private theorem block_65 : block 65 = true := by decide +kernel
private theorem block_66 : block 66 = true := by decide +kernel
private theorem block_67 : block 67 = true := by decide +kernel
private theorem block_68 : block 68 = true := by decide +kernel
private theorem block_69 : block 69 = true := by decide +kernel

theorem checked_S009 (b : ℕ) (hl : 63 ≤ b) (hh : b < 70) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 63 ∨ b = 64 ∨ b = 65 ∨ b = 66 ∨ b = 67 ∨ b = 68 ∨ b = 69 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_63
  · exact block_64
  · exact block_65
  · exact block_66
  · exact block_67
  · exact block_68
  · exact block_69

end BFAsymptotic.ExactNode.CachedNode15Sorted
