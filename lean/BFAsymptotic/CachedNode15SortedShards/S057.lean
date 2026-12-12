import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_399 : block 399 = true := by decide +kernel
private theorem block_400 : block 400 = true := by decide +kernel
private theorem block_401 : block 401 = true := by decide +kernel
private theorem block_402 : block 402 = true := by decide +kernel
private theorem block_403 : block 403 = true := by decide +kernel
private theorem block_404 : block 404 = true := by decide +kernel
private theorem block_405 : block 405 = true := by decide +kernel

theorem checked_S057 (b : ℕ) (hl : 399 ≤ b) (hh : b < 406) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 399 ∨ b = 400 ∨ b = 401 ∨ b = 402 ∨ b = 403 ∨ b = 404 ∨ b = 405 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_399
  · exact block_400
  · exact block_401
  · exact block_402
  · exact block_403
  · exact block_404
  · exact block_405

end BFAsymptotic.ExactNode.CachedNode15Sorted
