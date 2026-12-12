import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2142 : block 2142 = true := by decide +kernel
private theorem block_2143 : block 2143 = true := by decide +kernel
private theorem block_2144 : block 2144 = true := by decide +kernel
private theorem block_2145 : block 2145 = true := by decide +kernel
private theorem block_2146 : block 2146 = true := by decide +kernel
private theorem block_2147 : block 2147 = true := by decide +kernel
private theorem block_2148 : block 2148 = true := by decide +kernel

theorem checked_S306 (b : ℕ) (hl : 2142 ≤ b) (hh : b < 2149) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2142 ∨ b = 2143 ∨ b = 2144 ∨ b = 2145 ∨ b = 2146 ∨ b = 2147 ∨ b = 2148 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2142
  · exact block_2143
  · exact block_2144
  · exact block_2145
  · exact block_2146
  · exact block_2147
  · exact block_2148

end BFAsymptotic.ExactNode.CachedNode15Sorted
