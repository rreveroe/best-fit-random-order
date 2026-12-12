import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2072 : block 2072 = true := by decide +kernel
private theorem block_2073 : block 2073 = true := by decide +kernel
private theorem block_2074 : block 2074 = true := by decide +kernel
private theorem block_2075 : block 2075 = true := by decide +kernel
private theorem block_2076 : block 2076 = true := by decide +kernel
private theorem block_2077 : block 2077 = true := by decide +kernel
private theorem block_2078 : block 2078 = true := by decide +kernel
private theorem block_2079 : block 2079 = true := by decide +kernel
private theorem block_2080 : block 2080 = true := by decide +kernel
private theorem block_2081 : block 2081 = true := by decide +kernel
private theorem block_2082 : block 2082 = true := by decide +kernel
private theorem block_2083 : block 2083 = true := by decide +kernel
private theorem block_2084 : block 2084 = true := by decide +kernel
private theorem block_2085 : block 2085 = true := by decide +kernel

theorem checked_S148 (b : ℕ) (hl : 2072 ≤ b) (hh : b < 2086) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2072 ∨ b = 2073 ∨ b = 2074 ∨ b = 2075 ∨ b = 2076 ∨ b = 2077 ∨ b = 2078 ∨ b = 2079 ∨ b = 2080 ∨ b = 2081 ∨ b = 2082 ∨ b = 2083 ∨ b = 2084 ∨ b = 2085 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2072
  · exact block_2073
  · exact block_2074
  · exact block_2075
  · exact block_2076
  · exact block_2077
  · exact block_2078
  · exact block_2079
  · exact block_2080
  · exact block_2081
  · exact block_2082
  · exact block_2083
  · exact block_2084
  · exact block_2085

end BFAsymptotic.ExactNode.CachedNode22
