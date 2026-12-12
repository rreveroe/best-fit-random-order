import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1946 : block 1946 = true := by decide +kernel
private theorem block_1947 : block 1947 = true := by decide +kernel
private theorem block_1948 : block 1948 = true := by decide +kernel
private theorem block_1949 : block 1949 = true := by decide +kernel
private theorem block_1950 : block 1950 = true := by decide +kernel
private theorem block_1951 : block 1951 = true := by decide +kernel
private theorem block_1952 : block 1952 = true := by decide +kernel
private theorem block_1953 : block 1953 = true := by decide +kernel
private theorem block_1954 : block 1954 = true := by decide +kernel
private theorem block_1955 : block 1955 = true := by decide +kernel
private theorem block_1956 : block 1956 = true := by decide +kernel
private theorem block_1957 : block 1957 = true := by decide +kernel
private theorem block_1958 : block 1958 = true := by decide +kernel
private theorem block_1959 : block 1959 = true := by decide +kernel

theorem checked_S139 (b : ℕ) (hl : 1946 ≤ b) (hh : b < 1960) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1946 ∨ b = 1947 ∨ b = 1948 ∨ b = 1949 ∨ b = 1950 ∨ b = 1951 ∨ b = 1952 ∨ b = 1953 ∨ b = 1954 ∨ b = 1955 ∨ b = 1956 ∨ b = 1957 ∨ b = 1958 ∨ b = 1959 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1946
  · exact block_1947
  · exact block_1948
  · exact block_1949
  · exact block_1950
  · exact block_1951
  · exact block_1952
  · exact block_1953
  · exact block_1954
  · exact block_1955
  · exact block_1956
  · exact block_1957
  · exact block_1958
  · exact block_1959

end BFAsymptotic.ExactNode.CachedNode22
