import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1830 : block 1830 = true := by decide +kernel
private theorem block_1831 : block 1831 = true := by decide +kernel
private theorem block_1832 : block 1832 = true := by decide +kernel
private theorem block_1833 : block 1833 = true := by decide +kernel
private theorem block_1834 : block 1834 = true := by decide +kernel
private theorem block_1835 : block 1835 = true := by decide +kernel
private theorem block_1836 : block 1836 = true := by decide +kernel
private theorem block_1837 : block 1837 = true := by decide +kernel
private theorem block_1838 : block 1838 = true := by decide +kernel
private theorem block_1839 : block 1839 = true := by decide +kernel

theorem checked_S183 (b : ℕ) (hl : 1830 ≤ b) (hh : b < 1840) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1830 ∨ b = 1831 ∨ b = 1832 ∨ b = 1833 ∨ b = 1834 ∨ b = 1835 ∨ b = 1836 ∨ b = 1837 ∨ b = 1838 ∨ b = 1839 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1830
  · exact block_1831
  · exact block_1832
  · exact block_1833
  · exact block_1834
  · exact block_1835
  · exact block_1836
  · exact block_1837
  · exact block_1838
  · exact block_1839

end BFAsymptotic.ExactNode.CachedNode12
