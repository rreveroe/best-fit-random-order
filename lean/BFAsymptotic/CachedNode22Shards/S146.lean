import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2044 : block 2044 = true := by decide +kernel
private theorem block_2045 : block 2045 = true := by decide +kernel
private theorem block_2046 : block 2046 = true := by decide +kernel
private theorem block_2047 : block 2047 = true := by decide +kernel
private theorem block_2048 : block 2048 = true := by decide +kernel
private theorem block_2049 : block 2049 = true := by decide +kernel
private theorem block_2050 : block 2050 = true := by decide +kernel
private theorem block_2051 : block 2051 = true := by decide +kernel
private theorem block_2052 : block 2052 = true := by decide +kernel
private theorem block_2053 : block 2053 = true := by decide +kernel
private theorem block_2054 : block 2054 = true := by decide +kernel
private theorem block_2055 : block 2055 = true := by decide +kernel
private theorem block_2056 : block 2056 = true := by decide +kernel
private theorem block_2057 : block 2057 = true := by decide +kernel

theorem checked_S146 (b : ℕ) (hl : 2044 ≤ b) (hh : b < 2058) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2044 ∨ b = 2045 ∨ b = 2046 ∨ b = 2047 ∨ b = 2048 ∨ b = 2049 ∨ b = 2050 ∨ b = 2051 ∨ b = 2052 ∨ b = 2053 ∨ b = 2054 ∨ b = 2055 ∨ b = 2056 ∨ b = 2057 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2044
  · exact block_2045
  · exact block_2046
  · exact block_2047
  · exact block_2048
  · exact block_2049
  · exact block_2050
  · exact block_2051
  · exact block_2052
  · exact block_2053
  · exact block_2054
  · exact block_2055
  · exact block_2056
  · exact block_2057

end BFAsymptotic.ExactNode.CachedNode22
