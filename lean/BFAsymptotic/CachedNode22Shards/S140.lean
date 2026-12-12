import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1960 : block 1960 = true := by decide +kernel
private theorem block_1961 : block 1961 = true := by decide +kernel
private theorem block_1962 : block 1962 = true := by decide +kernel
private theorem block_1963 : block 1963 = true := by decide +kernel
private theorem block_1964 : block 1964 = true := by decide +kernel
private theorem block_1965 : block 1965 = true := by decide +kernel
private theorem block_1966 : block 1966 = true := by decide +kernel
private theorem block_1967 : block 1967 = true := by decide +kernel
private theorem block_1968 : block 1968 = true := by decide +kernel
private theorem block_1969 : block 1969 = true := by decide +kernel
private theorem block_1970 : block 1970 = true := by decide +kernel
private theorem block_1971 : block 1971 = true := by decide +kernel
private theorem block_1972 : block 1972 = true := by decide +kernel
private theorem block_1973 : block 1973 = true := by decide +kernel

theorem checked_S140 (b : ℕ) (hl : 1960 ≤ b) (hh : b < 1974) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1960 ∨ b = 1961 ∨ b = 1962 ∨ b = 1963 ∨ b = 1964 ∨ b = 1965 ∨ b = 1966 ∨ b = 1967 ∨ b = 1968 ∨ b = 1969 ∨ b = 1970 ∨ b = 1971 ∨ b = 1972 ∨ b = 1973 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1960
  · exact block_1961
  · exact block_1962
  · exact block_1963
  · exact block_1964
  · exact block_1965
  · exact block_1966
  · exact block_1967
  · exact block_1968
  · exact block_1969
  · exact block_1970
  · exact block_1971
  · exact block_1972
  · exact block_1973

end BFAsymptotic.ExactNode.CachedNode22
