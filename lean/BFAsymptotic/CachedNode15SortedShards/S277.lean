import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1939 : block 1939 = true := by decide +kernel
private theorem block_1940 : block 1940 = true := by decide +kernel
private theorem block_1941 : block 1941 = true := by decide +kernel
private theorem block_1942 : block 1942 = true := by decide +kernel
private theorem block_1943 : block 1943 = true := by decide +kernel
private theorem block_1944 : block 1944 = true := by decide +kernel
private theorem block_1945 : block 1945 = true := by decide +kernel

theorem checked_S277 (b : ℕ) (hl : 1939 ≤ b) (hh : b < 1946) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1939 ∨ b = 1940 ∨ b = 1941 ∨ b = 1942 ∨ b = 1943 ∨ b = 1944 ∨ b = 1945 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1939
  · exact block_1940
  · exact block_1941
  · exact block_1942
  · exact block_1943
  · exact block_1944
  · exact block_1945

end BFAsymptotic.ExactNode.CachedNode15Sorted
