import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2226 : block 2226 = true := by decide +kernel
private theorem block_2227 : block 2227 = true := by decide +kernel
private theorem block_2228 : block 2228 = true := by decide +kernel
private theorem block_2229 : block 2229 = true := by decide +kernel
private theorem block_2230 : block 2230 = true := by decide +kernel
private theorem block_2231 : block 2231 = true := by decide +kernel
private theorem block_2232 : block 2232 = true := by decide +kernel

theorem checked_S318 (b : ℕ) (hl : 2226 ≤ b) (hh : b < 2233) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2226 ∨ b = 2227 ∨ b = 2228 ∨ b = 2229 ∨ b = 2230 ∨ b = 2231 ∨ b = 2232 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2226
  · exact block_2227
  · exact block_2228
  · exact block_2229
  · exact block_2230
  · exact block_2231
  · exact block_2232

end BFAsymptotic.ExactNode.CachedNode15Sorted
