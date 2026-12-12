import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_20 : block 20 = true := by decide +kernel
private theorem block_21 : block 21 = true := by decide +kernel
private theorem block_22 : block 22 = true := by decide +kernel
private theorem block_23 : block 23 = true := by decide +kernel
private theorem block_24 : block 24 = true := by decide +kernel
private theorem block_25 : block 25 = true := by decide +kernel
private theorem block_26 : block 26 = true := by decide +kernel
private theorem block_27 : block 27 = true := by decide +kernel
private theorem block_28 : block 28 = true := by decide +kernel
private theorem block_29 : block 29 = true := by decide +kernel

theorem checked_S002 (b : ℕ) (hl : 20 ≤ b) (hh : b < 30) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 29 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29

end BFAsymptotic.ExactNode.CachedNode12
