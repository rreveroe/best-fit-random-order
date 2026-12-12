import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_266 : block 266 = true := by decide +kernel
private theorem block_267 : block 267 = true := by decide +kernel
private theorem block_268 : block 268 = true := by decide +kernel
private theorem block_269 : block 269 = true := by decide +kernel
private theorem block_270 : block 270 = true := by decide +kernel
private theorem block_271 : block 271 = true := by decide +kernel
private theorem block_272 : block 272 = true := by decide +kernel

theorem checked_S038 (b : ℕ) (hl : 266 ≤ b) (hh : b < 273) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 266 ∨ b = 267 ∨ b = 268 ∨ b = 269 ∨ b = 270 ∨ b = 271 ∨ b = 272 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_266
  · exact block_267
  · exact block_268
  · exact block_269
  · exact block_270
  · exact block_271
  · exact block_272

end BFAsymptotic.ExactNode.CachedNode15Sorted
