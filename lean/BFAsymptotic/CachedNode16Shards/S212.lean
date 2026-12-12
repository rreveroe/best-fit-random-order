import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1908 : block 1908 = true := by decide +kernel
private theorem block_1909 : block 1909 = true := by decide +kernel
private theorem block_1910 : block 1910 = true := by decide +kernel
private theorem block_1911 : block 1911 = true := by decide +kernel
private theorem block_1912 : block 1912 = true := by decide +kernel
private theorem block_1913 : block 1913 = true := by decide +kernel
private theorem block_1914 : block 1914 = true := by decide +kernel
private theorem block_1915 : block 1915 = true := by decide +kernel
private theorem block_1916 : block 1916 = true := by decide +kernel

theorem checked_S212 (b : ℕ) (hl : 1908 ≤ b) (hh : b < 1917) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1908 ∨ b = 1909 ∨ b = 1910 ∨ b = 1911 ∨ b = 1912 ∨ b = 1913 ∨ b = 1914 ∨ b = 1915 ∨ b = 1916 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1908
  · exact block_1909
  · exact block_1910
  · exact block_1911
  · exact block_1912
  · exact block_1913
  · exact block_1914
  · exact block_1915
  · exact block_1916

end BFAsymptotic.ExactNode.CachedNode16
