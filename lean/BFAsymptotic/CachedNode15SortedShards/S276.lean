import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1932 : block 1932 = true := by decide +kernel
private theorem block_1933 : block 1933 = true := by decide +kernel
private theorem block_1934 : block 1934 = true := by decide +kernel
private theorem block_1935 : block 1935 = true := by decide +kernel
private theorem block_1936 : block 1936 = true := by decide +kernel
private theorem block_1937 : block 1937 = true := by decide +kernel
private theorem block_1938 : block 1938 = true := by decide +kernel

theorem checked_S276 (b : ℕ) (hl : 1932 ≤ b) (hh : b < 1939) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1932 ∨ b = 1933 ∨ b = 1934 ∨ b = 1935 ∨ b = 1936 ∨ b = 1937 ∨ b = 1938 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1932
  · exact block_1933
  · exact block_1934
  · exact block_1935
  · exact block_1936
  · exact block_1937
  · exact block_1938

end BFAsymptotic.ExactNode.CachedNode15Sorted
