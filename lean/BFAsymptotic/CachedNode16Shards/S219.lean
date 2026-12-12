import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1971 : block 1971 = true := by decide +kernel
private theorem block_1972 : block 1972 = true := by decide +kernel
private theorem block_1973 : block 1973 = true := by decide +kernel
private theorem block_1974 : block 1974 = true := by decide +kernel
private theorem block_1975 : block 1975 = true := by decide +kernel
private theorem block_1976 : block 1976 = true := by decide +kernel
private theorem block_1977 : block 1977 = true := by decide +kernel
private theorem block_1978 : block 1978 = true := by decide +kernel
private theorem block_1979 : block 1979 = true := by decide +kernel

theorem checked_S219 (b : ℕ) (hl : 1971 ≤ b) (hh : b < 1980) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1971 ∨ b = 1972 ∨ b = 1973 ∨ b = 1974 ∨ b = 1975 ∨ b = 1976 ∨ b = 1977 ∨ b = 1978 ∨ b = 1979 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1971
  · exact block_1972
  · exact block_1973
  · exact block_1974
  · exact block_1975
  · exact block_1976
  · exact block_1977
  · exact block_1978
  · exact block_1979

end BFAsymptotic.ExactNode.CachedNode16
