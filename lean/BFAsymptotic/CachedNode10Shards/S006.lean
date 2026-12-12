import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_48 : block 48 = true := by decide +kernel
private theorem block_49 : block 49 = true := by decide +kernel
private theorem block_50 : block 50 = true := by decide +kernel
private theorem block_51 : block 51 = true := by decide +kernel
private theorem block_52 : block 52 = true := by decide +kernel
private theorem block_53 : block 53 = true := by decide +kernel
private theorem block_54 : block 54 = true := by decide +kernel
private theorem block_55 : block 55 = true := by decide +kernel

theorem checked_S006 (b : ℕ) (hl : 48 ≤ b) (hh : b < 56) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 48 ∨ b = 49 ∨ b = 50 ∨ b = 51 ∨ b = 52 ∨ b = 53 ∨ b = 54 ∨ b = 55 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_48
  · exact block_49
  · exact block_50
  · exact block_51
  · exact block_52
  · exact block_53
  · exact block_54
  · exact block_55

end BFAsymptotic.ExactNode.CachedNode10
