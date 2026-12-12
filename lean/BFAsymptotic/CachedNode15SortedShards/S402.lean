import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2814 : block 2814 = true := by decide +kernel
private theorem block_2815 : block 2815 = true := by decide +kernel
private theorem block_2816 : block 2816 = true := by decide +kernel
private theorem block_2817 : block 2817 = true := by decide +kernel
private theorem block_2818 : block 2818 = true := by decide +kernel
private theorem block_2819 : block 2819 = true := by decide +kernel
private theorem block_2820 : block 2820 = true := by decide +kernel

theorem checked_S402 (b : ℕ) (hl : 2814 ≤ b) (hh : b < 2821) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2814 ∨ b = 2815 ∨ b = 2816 ∨ b = 2817 ∨ b = 2818 ∨ b = 2819 ∨ b = 2820 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2814
  · exact block_2815
  · exact block_2816
  · exact block_2817
  · exact block_2818
  · exact block_2819
  · exact block_2820

end BFAsymptotic.ExactNode.CachedNode15Sorted
