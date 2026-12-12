import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_56 : block 56 = true := by decide +kernel
private theorem block_57 : block 57 = true := by decide +kernel
private theorem block_58 : block 58 = true := by decide +kernel
private theorem block_59 : block 59 = true := by decide +kernel
private theorem block_60 : block 60 = true := by decide +kernel
private theorem block_61 : block 61 = true := by decide +kernel
private theorem block_62 : block 62 = true := by decide +kernel
private theorem block_63 : block 63 = true := by decide +kernel

theorem checked_S007 (b : ℕ) (hl : 56 ≤ b) (hh : b < 64) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 56 ∨ b = 57 ∨ b = 58 ∨ b = 59 ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨ b = 63 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_56
  · exact block_57
  · exact block_58
  · exact block_59
  · exact block_60
  · exact block_61
  · exact block_62
  · exact block_63

end BFAsymptotic.ExactNode.CachedNode10
