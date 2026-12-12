import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1863 : block 1863 = true := by decide +kernel
private theorem block_1864 : block 1864 = true := by decide +kernel
private theorem block_1865 : block 1865 = true := by decide +kernel
private theorem block_1866 : block 1866 = true := by decide +kernel
private theorem block_1867 : block 1867 = true := by decide +kernel
private theorem block_1868 : block 1868 = true := by decide +kernel
private theorem block_1869 : block 1869 = true := by decide +kernel
private theorem block_1870 : block 1870 = true := by decide +kernel
private theorem block_1871 : block 1871 = true := by decide +kernel

theorem checked_S207 (b : ℕ) (hl : 1863 ≤ b) (hh : b < 1872) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1863 ∨ b = 1864 ∨ b = 1865 ∨ b = 1866 ∨ b = 1867 ∨ b = 1868 ∨ b = 1869 ∨ b = 1870 ∨ b = 1871 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1863
  · exact block_1864
  · exact block_1865
  · exact block_1866
  · exact block_1867
  · exact block_1868
  · exact block_1869
  · exact block_1870
  · exact block_1871

end BFAsymptotic.ExactNode.CachedNode16
