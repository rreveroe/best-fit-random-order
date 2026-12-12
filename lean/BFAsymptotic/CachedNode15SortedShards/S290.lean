import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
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

theorem checked_S290 (b : ℕ) (hl : 2030 ≤ b) (hh : b < 2037) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2030 ∨ b = 2031 ∨ b = 2032 ∨ b = 2033 ∨ b = 2034 ∨ b = 2035 ∨ b = 2036 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2030
  · exact block_2031
  · exact block_2032
  · exact block_2033
  · exact block_2034
  · exact block_2035
  · exact block_2036

end BFAsymptotic.ExactNode.CachedNode15Sorted
