import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1926 : block 1926 = true := by decide +kernel
private theorem block_1927 : block 1927 = true := by decide +kernel
private theorem block_1928 : block 1928 = true := by decide +kernel
private theorem block_1929 : block 1929 = true := by decide +kernel
private theorem block_1930 : block 1930 = true := by decide +kernel
private theorem block_1931 : block 1931 = true := by decide +kernel
private theorem block_1932 : block 1932 = true := by decide +kernel
private theorem block_1933 : block 1933 = true := by decide +kernel
private theorem block_1934 : block 1934 = true := by decide +kernel

theorem checked_S214 (b : ℕ) (hl : 1926 ≤ b) (hh : b < 1935) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1926 ∨ b = 1927 ∨ b = 1928 ∨ b = 1929 ∨ b = 1930 ∨ b = 1931 ∨ b = 1932 ∨ b = 1933 ∨ b = 1934 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1926
  · exact block_1927
  · exact block_1928
  · exact block_1929
  · exact block_1930
  · exact block_1931
  · exact block_1932
  · exact block_1933
  · exact block_1934

end BFAsymptotic.ExactNode.CachedNode16
