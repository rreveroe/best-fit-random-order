import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1728 : block 1728 = true := by decide +kernel
private theorem block_1729 : block 1729 = true := by decide +kernel
private theorem block_1730 : block 1730 = true := by decide +kernel
private theorem block_1731 : block 1731 = true := by decide +kernel
private theorem block_1732 : block 1732 = true := by decide +kernel
private theorem block_1733 : block 1733 = true := by decide +kernel
private theorem block_1734 : block 1734 = true := by decide +kernel
private theorem block_1735 : block 1735 = true := by decide +kernel
private theorem block_1736 : block 1736 = true := by decide +kernel

theorem checked_S192 (b : ℕ) (hl : 1728 ≤ b) (hh : b < 1737) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1728 ∨ b = 1729 ∨ b = 1730 ∨ b = 1731 ∨ b = 1732 ∨ b = 1733 ∨ b = 1734 ∨ b = 1735 ∨ b = 1736 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1728
  · exact block_1729
  · exact block_1730
  · exact block_1731
  · exact block_1732
  · exact block_1733
  · exact block_1734
  · exact block_1735
  · exact block_1736

end BFAsymptotic.ExactNode.CachedNode16
