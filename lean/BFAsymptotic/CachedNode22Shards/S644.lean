import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9016 : block 9016 = true := by decide +kernel
private theorem block_9017 : block 9017 = true := by decide +kernel
private theorem block_9018 : block 9018 = true := by decide +kernel
private theorem block_9019 : block 9019 = true := by decide +kernel
private theorem block_9020 : block 9020 = true := by decide +kernel
private theorem block_9021 : block 9021 = true := by decide +kernel
private theorem block_9022 : block 9022 = true := by decide +kernel
private theorem block_9023 : block 9023 = true := by decide +kernel
private theorem block_9024 : block 9024 = true := by decide +kernel
private theorem block_9025 : block 9025 = true := by decide +kernel
private theorem block_9026 : block 9026 = true := by decide +kernel
private theorem block_9027 : block 9027 = true := by decide +kernel
private theorem block_9028 : block 9028 = true := by decide +kernel
private theorem block_9029 : block 9029 = true := by decide +kernel

theorem checked_S644 (b : ℕ) (hl : 9016 ≤ b) (hh : b < 9030) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9016 ∨ b = 9017 ∨ b = 9018 ∨ b = 9019 ∨ b = 9020 ∨ b = 9021 ∨ b = 9022 ∨ b = 9023 ∨ b = 9024 ∨ b = 9025 ∨ b = 9026 ∨ b = 9027 ∨ b = 9028 ∨ b = 9029 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9016
  · exact block_9017
  · exact block_9018
  · exact block_9019
  · exact block_9020
  · exact block_9021
  · exact block_9022
  · exact block_9023
  · exact block_9024
  · exact block_9025
  · exact block_9026
  · exact block_9027
  · exact block_9028
  · exact block_9029

end BFAsymptotic.ExactNode.CachedNode22
