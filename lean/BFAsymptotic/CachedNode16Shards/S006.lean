import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_54 : block 54 = true := by decide +kernel
private theorem block_55 : block 55 = true := by decide +kernel
private theorem block_56 : block 56 = true := by decide +kernel
private theorem block_57 : block 57 = true := by decide +kernel
private theorem block_58 : block 58 = true := by decide +kernel
private theorem block_59 : block 59 = true := by decide +kernel
private theorem block_60 : block 60 = true := by decide +kernel
private theorem block_61 : block 61 = true := by decide +kernel
private theorem block_62 : block 62 = true := by decide +kernel

theorem checked_S006 (b : ℕ) (hl : 54 ≤ b) (hh : b < 63) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 54 ∨ b = 55 ∨ b = 56 ∨ b = 57 ∨ b = 58 ∨ b = 59 ∨ b = 60 ∨ b = 61 ∨ b = 62 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_54
  · exact block_55
  · exact block_56
  · exact block_57
  · exact block_58
  · exact block_59
  · exact block_60
  · exact block_61
  · exact block_62

end BFAsymptotic.ExactNode.CachedNode16
