import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2968 : block 2968 = true := by decide +kernel
private theorem block_2969 : block 2969 = true := by decide +kernel
private theorem block_2970 : block 2970 = true := by decide +kernel
private theorem block_2971 : block 2971 = true := by decide +kernel
private theorem block_2972 : block 2972 = true := by decide +kernel
private theorem block_2973 : block 2973 = true := by decide +kernel
private theorem block_2974 : block 2974 = true := by decide +kernel

theorem checked_S424 (b : ℕ) (hl : 2968 ≤ b) (hh : b < 2975) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2968 ∨ b = 2969 ∨ b = 2970 ∨ b = 2971 ∨ b = 2972 ∨ b = 2973 ∨ b = 2974 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2968
  · exact block_2969
  · exact block_2970
  · exact block_2971
  · exact block_2972
  · exact block_2973
  · exact block_2974

end BFAsymptotic.ExactNode.CachedNode15Sorted
