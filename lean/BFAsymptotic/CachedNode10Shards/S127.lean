import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1016 : block 1016 = true := by decide +kernel
private theorem block_1017 : block 1017 = true := by decide +kernel
private theorem block_1018 : block 1018 = true := by decide +kernel
private theorem block_1019 : block 1019 = true := by decide +kernel
private theorem block_1020 : block 1020 = true := by decide +kernel
private theorem block_1021 : block 1021 = true := by decide +kernel
private theorem block_1022 : block 1022 = true := by decide +kernel
private theorem block_1023 : block 1023 = true := by decide +kernel

theorem checked_S127 (b : ℕ) (hl : 1016 ≤ b) (hh : b < 1024) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 1016 ∨ b = 1017 ∨ b = 1018 ∨ b = 1019 ∨ b = 1020 ∨ b = 1021 ∨ b = 1022 ∨ b = 1023 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1016
  · exact block_1017
  · exact block_1018
  · exact block_1019
  · exact block_1020
  · exact block_1021
  · exact block_1022
  · exact block_1023

end BFAsymptotic.ExactNode.CachedNode10
