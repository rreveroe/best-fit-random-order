import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3066 : block 3066 = true := by decide +kernel
private theorem block_3067 : block 3067 = true := by decide +kernel
private theorem block_3068 : block 3068 = true := by decide +kernel
private theorem block_3069 : block 3069 = true := by decide +kernel
private theorem block_3070 : block 3070 = true := by decide +kernel
private theorem block_3071 : block 3071 = true := by decide +kernel
private theorem block_3072 : block 3072 = true := by decide +kernel

theorem checked_S438 (b : ℕ) (hl : 3066 ≤ b) (hh : b < 3073) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3066 ∨ b = 3067 ∨ b = 3068 ∨ b = 3069 ∨ b = 3070 ∨ b = 3071 ∨ b = 3072 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3066
  · exact block_3067
  · exact block_3068
  · exact block_3069
  · exact block_3070
  · exact block_3071
  · exact block_3072

end BFAsymptotic.ExactNode.CachedNode15Sorted
