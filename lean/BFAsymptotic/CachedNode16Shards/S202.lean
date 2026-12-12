import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1818 : block 1818 = true := by decide +kernel
private theorem block_1819 : block 1819 = true := by decide +kernel
private theorem block_1820 : block 1820 = true := by decide +kernel
private theorem block_1821 : block 1821 = true := by decide +kernel
private theorem block_1822 : block 1822 = true := by decide +kernel
private theorem block_1823 : block 1823 = true := by decide +kernel
private theorem block_1824 : block 1824 = true := by decide +kernel
private theorem block_1825 : block 1825 = true := by decide +kernel
private theorem block_1826 : block 1826 = true := by decide +kernel

theorem checked_S202 (b : ℕ) (hl : 1818 ≤ b) (hh : b < 1827) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1818 ∨ b = 1819 ∨ b = 1820 ∨ b = 1821 ∨ b = 1822 ∨ b = 1823 ∨ b = 1824 ∨ b = 1825 ∨ b = 1826 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1818
  · exact block_1819
  · exact block_1820
  · exact block_1821
  · exact block_1822
  · exact block_1823
  · exact block_1824
  · exact block_1825
  · exact block_1826

end BFAsymptotic.ExactNode.CachedNode16
