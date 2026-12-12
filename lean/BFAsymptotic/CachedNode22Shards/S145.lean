import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2030 : block 2030 = true := by decide +kernel
private theorem block_2031 : block 2031 = true := by decide +kernel
private theorem block_2032 : block 2032 = true := by decide +kernel
private theorem block_2033 : block 2033 = true := by decide +kernel
private theorem block_2034 : block 2034 = true := by decide +kernel
private theorem block_2035 : block 2035 = true := by decide +kernel
private theorem block_2036 : block 2036 = true := by decide +kernel
private theorem block_2037 : block 2037 = true := by decide +kernel
private theorem block_2038 : block 2038 = true := by decide +kernel
private theorem block_2039 : block 2039 = true := by decide +kernel
private theorem block_2040 : block 2040 = true := by decide +kernel
private theorem block_2041 : block 2041 = true := by decide +kernel
private theorem block_2042 : block 2042 = true := by decide +kernel
private theorem block_2043 : block 2043 = true := by decide +kernel

theorem checked_S145 (b : ℕ) (hl : 2030 ≤ b) (hh : b < 2044) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2030 ∨ b = 2031 ∨ b = 2032 ∨ b = 2033 ∨ b = 2034 ∨ b = 2035 ∨ b = 2036 ∨ b = 2037 ∨ b = 2038 ∨ b = 2039 ∨ b = 2040 ∨ b = 2041 ∨ b = 2042 ∨ b = 2043 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2030
  · exact block_2031
  · exact block_2032
  · exact block_2033
  · exact block_2034
  · exact block_2035
  · exact block_2036
  · exact block_2037
  · exact block_2038
  · exact block_2039
  · exact block_2040
  · exact block_2041
  · exact block_2042
  · exact block_2043

end BFAsymptotic.ExactNode.CachedNode22
