import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2212 : block 2212 = true := by decide +kernel
private theorem block_2213 : block 2213 = true := by decide +kernel
private theorem block_2214 : block 2214 = true := by decide +kernel
private theorem block_2215 : block 2215 = true := by decide +kernel
private theorem block_2216 : block 2216 = true := by decide +kernel
private theorem block_2217 : block 2217 = true := by decide +kernel
private theorem block_2218 : block 2218 = true := by decide +kernel

theorem checked_S316 (b : ℕ) (hl : 2212 ≤ b) (hh : b < 2219) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2212 ∨ b = 2213 ∨ b = 2214 ∨ b = 2215 ∨ b = 2216 ∨ b = 2217 ∨ b = 2218 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2212
  · exact block_2213
  · exact block_2214
  · exact block_2215
  · exact block_2216
  · exact block_2217
  · exact block_2218

end BFAsymptotic.ExactNode.CachedNode15Sorted
