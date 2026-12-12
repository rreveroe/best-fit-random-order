import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_1939 : block 1939 = true := by decide +kernel
private theorem block_1940 : block 1940 = true := by decide +kernel
private theorem block_1941 : block 1941 = true := by decide +kernel
private theorem block_1942 : block 1942 = true := by decide +kernel
private theorem block_1943 : block 1943 = true := by decide +kernel
private theorem block_1944 : block 1944 = true := by decide +kernel
private theorem block_1945 : block 1945 = true := by decide +kernel

theorem checked_S138 (b : ℕ) (hl : 1932 ≤ b) (hh : b < 1946) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1932 ∨ b = 1933 ∨ b = 1934 ∨ b = 1935 ∨ b = 1936 ∨ b = 1937 ∨ b = 1938 ∨ b = 1939 ∨ b = 1940 ∨ b = 1941 ∨ b = 1942 ∨ b = 1943 ∨ b = 1944 ∨ b = 1945 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1932
  · exact block_1933
  · exact block_1934
  · exact block_1935
  · exact block_1936
  · exact block_1937
  · exact block_1938
  · exact block_1939
  · exact block_1940
  · exact block_1941
  · exact block_1942
  · exact block_1943
  · exact block_1944
  · exact block_1945

end BFAsymptotic.ExactNode.CachedNode22
