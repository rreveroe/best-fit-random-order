import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1792 : block 1792 = true := by decide +kernel
private theorem block_1793 : block 1793 = true := by decide +kernel
private theorem block_1794 : block 1794 = true := by decide +kernel
private theorem block_1795 : block 1795 = true := by decide +kernel
private theorem block_1796 : block 1796 = true := by decide +kernel
private theorem block_1797 : block 1797 = true := by decide +kernel
private theorem block_1798 : block 1798 = true := by decide +kernel
private theorem block_1799 : block 1799 = true := by decide +kernel
private theorem block_1800 : block 1800 = true := by decide +kernel
private theorem block_1801 : block 1801 = true := by decide +kernel
private theorem block_1802 : block 1802 = true := by decide +kernel
private theorem block_1803 : block 1803 = true := by decide +kernel
private theorem block_1804 : block 1804 = true := by decide +kernel
private theorem block_1805 : block 1805 = true := by decide +kernel

theorem checked_S128 (b : ℕ) (hl : 1792 ≤ b) (hh : b < 1806) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1792 ∨ b = 1793 ∨ b = 1794 ∨ b = 1795 ∨ b = 1796 ∨ b = 1797 ∨ b = 1798 ∨ b = 1799 ∨ b = 1800 ∨ b = 1801 ∨ b = 1802 ∨ b = 1803 ∨ b = 1804 ∨ b = 1805 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1792
  · exact block_1793
  · exact block_1794
  · exact block_1795
  · exact block_1796
  · exact block_1797
  · exact block_1798
  · exact block_1799
  · exact block_1800
  · exact block_1801
  · exact block_1802
  · exact block_1803
  · exact block_1804
  · exact block_1805

end BFAsymptotic.ExactNode.CachedNode22
