import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4018 : block 4018 = true := by decide +kernel
private theorem block_4019 : block 4019 = true := by decide +kernel
private theorem block_4020 : block 4020 = true := by decide +kernel
private theorem block_4021 : block 4021 = true := by decide +kernel
private theorem block_4022 : block 4022 = true := by decide +kernel
private theorem block_4023 : block 4023 = true := by decide +kernel
private theorem block_4024 : block 4024 = true := by decide +kernel
private theorem block_4025 : block 4025 = true := by decide +kernel
private theorem block_4026 : block 4026 = true := by decide +kernel
private theorem block_4027 : block 4027 = true := by decide +kernel
private theorem block_4028 : block 4028 = true := by decide +kernel
private theorem block_4029 : block 4029 = true := by decide +kernel
private theorem block_4030 : block 4030 = true := by decide +kernel
private theorem block_4031 : block 4031 = true := by decide +kernel

theorem checked_S287 (b : ℕ) (hl : 4018 ≤ b) (hh : b < 4032) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4018 ∨ b = 4019 ∨ b = 4020 ∨ b = 4021 ∨ b = 4022 ∨ b = 4023 ∨ b = 4024 ∨ b = 4025 ∨ b = 4026 ∨ b = 4027 ∨ b = 4028 ∨ b = 4029 ∨ b = 4030 ∨ b = 4031 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4018
  · exact block_4019
  · exact block_4020
  · exact block_4021
  · exact block_4022
  · exact block_4023
  · exact block_4024
  · exact block_4025
  · exact block_4026
  · exact block_4027
  · exact block_4028
  · exact block_4029
  · exact block_4030
  · exact block_4031

end BFAsymptotic.ExactNode.CachedNode22
