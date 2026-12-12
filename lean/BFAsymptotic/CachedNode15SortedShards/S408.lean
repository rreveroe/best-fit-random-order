import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2856 : block 2856 = true := by decide +kernel
private theorem block_2857 : block 2857 = true := by decide +kernel
private theorem block_2858 : block 2858 = true := by decide +kernel
private theorem block_2859 : block 2859 = true := by decide +kernel
private theorem block_2860 : block 2860 = true := by decide +kernel
private theorem block_2861 : block 2861 = true := by decide +kernel
private theorem block_2862 : block 2862 = true := by decide +kernel

theorem checked_S408 (b : ℕ) (hl : 2856 ≤ b) (hh : b < 2863) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2856 ∨ b = 2857 ∨ b = 2858 ∨ b = 2859 ∨ b = 2860 ∨ b = 2861 ∨ b = 2862 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2856
  · exact block_2857
  · exact block_2858
  · exact block_2859
  · exact block_2860
  · exact block_2861
  · exact block_2862

end BFAsymptotic.ExactNode.CachedNode15Sorted
