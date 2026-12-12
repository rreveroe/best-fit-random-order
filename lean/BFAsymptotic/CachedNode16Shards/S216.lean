import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1944 : block 1944 = true := by decide +kernel
private theorem block_1945 : block 1945 = true := by decide +kernel
private theorem block_1946 : block 1946 = true := by decide +kernel
private theorem block_1947 : block 1947 = true := by decide +kernel
private theorem block_1948 : block 1948 = true := by decide +kernel
private theorem block_1949 : block 1949 = true := by decide +kernel
private theorem block_1950 : block 1950 = true := by decide +kernel
private theorem block_1951 : block 1951 = true := by decide +kernel
private theorem block_1952 : block 1952 = true := by decide +kernel

theorem checked_S216 (b : ℕ) (hl : 1944 ≤ b) (hh : b < 1953) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1944 ∨ b = 1945 ∨ b = 1946 ∨ b = 1947 ∨ b = 1948 ∨ b = 1949 ∨ b = 1950 ∨ b = 1951 ∨ b = 1952 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1944
  · exact block_1945
  · exact block_1946
  · exact block_1947
  · exact block_1948
  · exact block_1949
  · exact block_1950
  · exact block_1951
  · exact block_1952

end BFAsymptotic.ExactNode.CachedNode16
