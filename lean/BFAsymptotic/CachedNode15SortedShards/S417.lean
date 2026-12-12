import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2919 : block 2919 = true := by decide +kernel
private theorem block_2920 : block 2920 = true := by decide +kernel
private theorem block_2921 : block 2921 = true := by decide +kernel
private theorem block_2922 : block 2922 = true := by decide +kernel
private theorem block_2923 : block 2923 = true := by decide +kernel
private theorem block_2924 : block 2924 = true := by decide +kernel
private theorem block_2925 : block 2925 = true := by decide +kernel

theorem checked_S417 (b : ℕ) (hl : 2919 ≤ b) (hh : b < 2926) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2919 ∨ b = 2920 ∨ b = 2921 ∨ b = 2922 ∨ b = 2923 ∨ b = 2924 ∨ b = 2925 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2919
  · exact block_2920
  · exact block_2921
  · exact block_2922
  · exact block_2923
  · exact block_2924
  · exact block_2925

end BFAsymptotic.ExactNode.CachedNode15Sorted
