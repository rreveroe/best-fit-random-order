import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4014 : block 4014 = true := by decide +kernel
private theorem block_4015 : block 4015 = true := by decide +kernel
private theorem block_4016 : block 4016 = true := by decide +kernel
private theorem block_4017 : block 4017 = true := by decide +kernel
private theorem block_4018 : block 4018 = true := by decide +kernel
private theorem block_4019 : block 4019 = true := by decide +kernel
private theorem block_4020 : block 4020 = true := by decide +kernel
private theorem block_4021 : block 4021 = true := by decide +kernel
private theorem block_4022 : block 4022 = true := by decide +kernel

theorem checked_S446 (b : ℕ) (hl : 4014 ≤ b) (hh : b < 4023) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4014 ∨ b = 4015 ∨ b = 4016 ∨ b = 4017 ∨ b = 4018 ∨ b = 4019 ∨ b = 4020 ∨ b = 4021 ∨ b = 4022 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4014
  · exact block_4015
  · exact block_4016
  · exact block_4017
  · exact block_4018
  · exact block_4019
  · exact block_4020
  · exact block_4021
  · exact block_4022

end BFAsymptotic.ExactNode.CachedNode16
