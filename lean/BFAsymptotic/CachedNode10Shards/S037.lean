import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_296 : block 296 = true := by decide +kernel
private theorem block_297 : block 297 = true := by decide +kernel
private theorem block_298 : block 298 = true := by decide +kernel
private theorem block_299 : block 299 = true := by decide +kernel
private theorem block_300 : block 300 = true := by decide +kernel
private theorem block_301 : block 301 = true := by decide +kernel
private theorem block_302 : block 302 = true := by decide +kernel
private theorem block_303 : block 303 = true := by decide +kernel

theorem checked_S037 (b : ℕ) (hl : 296 ≤ b) (hh : b < 304) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 296 ∨ b = 297 ∨ b = 298 ∨ b = 299 ∨ b = 300 ∨ b = 301 ∨ b = 302 ∨ b = 303 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_296
  · exact block_297
  · exact block_298
  · exact block_299
  · exact block_300
  · exact block_301
  · exact block_302
  · exact block_303

end BFAsymptotic.ExactNode.CachedNode10
