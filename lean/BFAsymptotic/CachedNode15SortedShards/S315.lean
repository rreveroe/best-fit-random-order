import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2205 : block 2205 = true := by decide +kernel
private theorem block_2206 : block 2206 = true := by decide +kernel
private theorem block_2207 : block 2207 = true := by decide +kernel
private theorem block_2208 : block 2208 = true := by decide +kernel
private theorem block_2209 : block 2209 = true := by decide +kernel
private theorem block_2210 : block 2210 = true := by decide +kernel
private theorem block_2211 : block 2211 = true := by decide +kernel

theorem checked_S315 (b : ℕ) (hl : 2205 ≤ b) (hh : b < 2212) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2205 ∨ b = 2206 ∨ b = 2207 ∨ b = 2208 ∨ b = 2209 ∨ b = 2210 ∨ b = 2211 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2205
  · exact block_2206
  · exact block_2207
  · exact block_2208
  · exact block_2209
  · exact block_2210
  · exact block_2211

end BFAsymptotic.ExactNode.CachedNode15Sorted
