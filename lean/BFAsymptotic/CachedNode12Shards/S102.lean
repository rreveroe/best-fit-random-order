import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1020 : block 1020 = true := by decide +kernel
private theorem block_1021 : block 1021 = true := by decide +kernel
private theorem block_1022 : block 1022 = true := by decide +kernel
private theorem block_1023 : block 1023 = true := by decide +kernel
private theorem block_1024 : block 1024 = true := by decide +kernel
private theorem block_1025 : block 1025 = true := by decide +kernel
private theorem block_1026 : block 1026 = true := by decide +kernel
private theorem block_1027 : block 1027 = true := by decide +kernel
private theorem block_1028 : block 1028 = true := by decide +kernel
private theorem block_1029 : block 1029 = true := by decide +kernel

theorem checked_S102 (b : ℕ) (hl : 1020 ≤ b) (hh : b < 1030) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1020 ∨ b = 1021 ∨ b = 1022 ∨ b = 1023 ∨ b = 1024 ∨ b = 1025 ∨ b = 1026 ∨ b = 1027 ∨ b = 1028 ∨ b = 1029 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1020
  · exact block_1021
  · exact block_1022
  · exact block_1023
  · exact block_1024
  · exact block_1025
  · exact block_1026
  · exact block_1027
  · exact block_1028
  · exact block_1029

end BFAsymptotic.ExactNode.CachedNode12
