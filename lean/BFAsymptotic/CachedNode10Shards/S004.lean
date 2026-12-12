import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_32 : block 32 = true := by decide +kernel
private theorem block_33 : block 33 = true := by decide +kernel
private theorem block_34 : block 34 = true := by decide +kernel
private theorem block_35 : block 35 = true := by decide +kernel
private theorem block_36 : block 36 = true := by decide +kernel
private theorem block_37 : block 37 = true := by decide +kernel
private theorem block_38 : block 38 = true := by decide +kernel
private theorem block_39 : block 39 = true := by decide +kernel

theorem checked_S004 (b : ℕ) (hl : 32 ≤ b) (hh : b < 40) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 32 ∨ b = 33 ∨ b = 34 ∨ b = 35 ∨ b = 36 ∨ b = 37 ∨ b = 38 ∨ b = 39 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39

end BFAsymptotic.ExactNode.CachedNode10
