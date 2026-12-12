import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1022 : block 1022 = true := by decide +kernel
private theorem block_1023 : block 1023 = true := by decide +kernel
private theorem block_1024 : block 1024 = true := by decide +kernel
private theorem block_1025 : block 1025 = true := by decide +kernel
private theorem block_1026 : block 1026 = true := by decide +kernel
private theorem block_1027 : block 1027 = true := by decide +kernel
private theorem block_1028 : block 1028 = true := by decide +kernel

theorem checked_S146 (b : ℕ) (hl : 1022 ≤ b) (hh : b < 1029) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1022 ∨ b = 1023 ∨ b = 1024 ∨ b = 1025 ∨ b = 1026 ∨ b = 1027 ∨ b = 1028 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1022
  · exact block_1023
  · exact block_1024
  · exact block_1025
  · exact block_1026
  · exact block_1027
  · exact block_1028

end BFAsymptotic.ExactNode.CachedNode15Sorted
