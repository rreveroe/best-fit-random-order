import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2034 : block 2034 = true := by decide +kernel
private theorem block_2035 : block 2035 = true := by decide +kernel
private theorem block_2036 : block 2036 = true := by decide +kernel
private theorem block_2037 : block 2037 = true := by decide +kernel
private theorem block_2038 : block 2038 = true := by decide +kernel
private theorem block_2039 : block 2039 = true := by decide +kernel
private theorem block_2040 : block 2040 = true := by decide +kernel
private theorem block_2041 : block 2041 = true := by decide +kernel
private theorem block_2042 : block 2042 = true := by decide +kernel

theorem checked_S226 (b : ℕ) (hl : 2034 ≤ b) (hh : b < 2043) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2034 ∨ b = 2035 ∨ b = 2036 ∨ b = 2037 ∨ b = 2038 ∨ b = 2039 ∨ b = 2040 ∨ b = 2041 ∨ b = 2042 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2034
  · exact block_2035
  · exact block_2036
  · exact block_2037
  · exact block_2038
  · exact block_2039
  · exact block_2040
  · exact block_2041
  · exact block_2042

end BFAsymptotic.ExactNode.CachedNode16
