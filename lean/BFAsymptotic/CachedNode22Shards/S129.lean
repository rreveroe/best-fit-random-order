import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1806 : block 1806 = true := by decide +kernel
private theorem block_1807 : block 1807 = true := by decide +kernel
private theorem block_1808 : block 1808 = true := by decide +kernel
private theorem block_1809 : block 1809 = true := by decide +kernel
private theorem block_1810 : block 1810 = true := by decide +kernel
private theorem block_1811 : block 1811 = true := by decide +kernel
private theorem block_1812 : block 1812 = true := by decide +kernel
private theorem block_1813 : block 1813 = true := by decide +kernel
private theorem block_1814 : block 1814 = true := by decide +kernel
private theorem block_1815 : block 1815 = true := by decide +kernel
private theorem block_1816 : block 1816 = true := by decide +kernel
private theorem block_1817 : block 1817 = true := by decide +kernel
private theorem block_1818 : block 1818 = true := by decide +kernel
private theorem block_1819 : block 1819 = true := by decide +kernel

theorem checked_S129 (b : ℕ) (hl : 1806 ≤ b) (hh : b < 1820) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1806 ∨ b = 1807 ∨ b = 1808 ∨ b = 1809 ∨ b = 1810 ∨ b = 1811 ∨ b = 1812 ∨ b = 1813 ∨ b = 1814 ∨ b = 1815 ∨ b = 1816 ∨ b = 1817 ∨ b = 1818 ∨ b = 1819 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1806
  · exact block_1807
  · exact block_1808
  · exact block_1809
  · exact block_1810
  · exact block_1811
  · exact block_1812
  · exact block_1813
  · exact block_1814
  · exact block_1815
  · exact block_1816
  · exact block_1817
  · exact block_1818
  · exact block_1819

end BFAsymptotic.ExactNode.CachedNode22
