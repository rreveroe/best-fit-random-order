import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1820 : block 1820 = true := by decide +kernel
private theorem block_1821 : block 1821 = true := by decide +kernel
private theorem block_1822 : block 1822 = true := by decide +kernel
private theorem block_1823 : block 1823 = true := by decide +kernel
private theorem block_1824 : block 1824 = true := by decide +kernel
private theorem block_1825 : block 1825 = true := by decide +kernel
private theorem block_1826 : block 1826 = true := by decide +kernel
private theorem block_1827 : block 1827 = true := by decide +kernel
private theorem block_1828 : block 1828 = true := by decide +kernel
private theorem block_1829 : block 1829 = true := by decide +kernel
private theorem block_1830 : block 1830 = true := by decide +kernel
private theorem block_1831 : block 1831 = true := by decide +kernel
private theorem block_1832 : block 1832 = true := by decide +kernel
private theorem block_1833 : block 1833 = true := by decide +kernel

theorem checked_S130 (b : ℕ) (hl : 1820 ≤ b) (hh : b < 1834) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1820 ∨ b = 1821 ∨ b = 1822 ∨ b = 1823 ∨ b = 1824 ∨ b = 1825 ∨ b = 1826 ∨ b = 1827 ∨ b = 1828 ∨ b = 1829 ∨ b = 1830 ∨ b = 1831 ∨ b = 1832 ∨ b = 1833 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1820
  · exact block_1821
  · exact block_1822
  · exact block_1823
  · exact block_1824
  · exact block_1825
  · exact block_1826
  · exact block_1827
  · exact block_1828
  · exact block_1829
  · exact block_1830
  · exact block_1831
  · exact block_1832
  · exact block_1833

end BFAsymptotic.ExactNode.CachedNode22
