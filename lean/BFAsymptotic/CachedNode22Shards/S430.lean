import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6020 : block 6020 = true := by decide +kernel
private theorem block_6021 : block 6021 = true := by decide +kernel
private theorem block_6022 : block 6022 = true := by decide +kernel
private theorem block_6023 : block 6023 = true := by decide +kernel
private theorem block_6024 : block 6024 = true := by decide +kernel
private theorem block_6025 : block 6025 = true := by decide +kernel
private theorem block_6026 : block 6026 = true := by decide +kernel
private theorem block_6027 : block 6027 = true := by decide +kernel
private theorem block_6028 : block 6028 = true := by decide +kernel
private theorem block_6029 : block 6029 = true := by decide +kernel
private theorem block_6030 : block 6030 = true := by decide +kernel
private theorem block_6031 : block 6031 = true := by decide +kernel
private theorem block_6032 : block 6032 = true := by decide +kernel
private theorem block_6033 : block 6033 = true := by decide +kernel

theorem checked_S430 (b : ℕ) (hl : 6020 ≤ b) (hh : b < 6034) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6020 ∨ b = 6021 ∨ b = 6022 ∨ b = 6023 ∨ b = 6024 ∨ b = 6025 ∨ b = 6026 ∨ b = 6027 ∨ b = 6028 ∨ b = 6029 ∨ b = 6030 ∨ b = 6031 ∨ b = 6032 ∨ b = 6033 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6020
  · exact block_6021
  · exact block_6022
  · exact block_6023
  · exact block_6024
  · exact block_6025
  · exact block_6026
  · exact block_6027
  · exact block_6028
  · exact block_6029
  · exact block_6030
  · exact block_6031
  · exact block_6032
  · exact block_6033

end BFAsymptotic.ExactNode.CachedNode22
