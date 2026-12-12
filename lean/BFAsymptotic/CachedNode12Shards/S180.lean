import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1800 : block 1800 = true := by decide +kernel
private theorem block_1801 : block 1801 = true := by decide +kernel
private theorem block_1802 : block 1802 = true := by decide +kernel
private theorem block_1803 : block 1803 = true := by decide +kernel
private theorem block_1804 : block 1804 = true := by decide +kernel
private theorem block_1805 : block 1805 = true := by decide +kernel
private theorem block_1806 : block 1806 = true := by decide +kernel
private theorem block_1807 : block 1807 = true := by decide +kernel
private theorem block_1808 : block 1808 = true := by decide +kernel
private theorem block_1809 : block 1809 = true := by decide +kernel

theorem checked_S180 (b : ℕ) (hl : 1800 ≤ b) (hh : b < 1810) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1800 ∨ b = 1801 ∨ b = 1802 ∨ b = 1803 ∨ b = 1804 ∨ b = 1805 ∨ b = 1806 ∨ b = 1807 ∨ b = 1808 ∨ b = 1809 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1800
  · exact block_1801
  · exact block_1802
  · exact block_1803
  · exact block_1804
  · exact block_1805
  · exact block_1806
  · exact block_1807
  · exact block_1808
  · exact block_1809

end BFAsymptotic.ExactNode.CachedNode12
