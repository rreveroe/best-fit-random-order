import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1791 : block 1791 = true := by decide +kernel
private theorem block_1792 : block 1792 = true := by decide +kernel
private theorem block_1793 : block 1793 = true := by decide +kernel
private theorem block_1794 : block 1794 = true := by decide +kernel
private theorem block_1795 : block 1795 = true := by decide +kernel
private theorem block_1796 : block 1796 = true := by decide +kernel
private theorem block_1797 : block 1797 = true := by decide +kernel
private theorem block_1798 : block 1798 = true := by decide +kernel
private theorem block_1799 : block 1799 = true := by decide +kernel

theorem checked_S199 (b : ℕ) (hl : 1791 ≤ b) (hh : b < 1800) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1791 ∨ b = 1792 ∨ b = 1793 ∨ b = 1794 ∨ b = 1795 ∨ b = 1796 ∨ b = 1797 ∨ b = 1798 ∨ b = 1799 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1791
  · exact block_1792
  · exact block_1793
  · exact block_1794
  · exact block_1795
  · exact block_1796
  · exact block_1797
  · exact block_1798
  · exact block_1799

end BFAsymptotic.ExactNode.CachedNode16
