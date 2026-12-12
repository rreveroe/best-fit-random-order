import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_16 : block 16 = true := by decide +kernel
private theorem block_17 : block 17 = true := by decide +kernel
private theorem block_18 : block 18 = true := by decide +kernel
private theorem block_19 : block 19 = true := by decide +kernel
private theorem block_20 : block 20 = true := by decide +kernel
private theorem block_21 : block 21 = true := by decide +kernel
private theorem block_22 : block 22 = true := by decide +kernel
private theorem block_23 : block 23 = true := by decide +kernel

theorem checked_S002 (b : ℕ) (hl : 16 ≤ b) (hh : b < 24) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23

end BFAsymptotic.ExactNode.CachedNode10
