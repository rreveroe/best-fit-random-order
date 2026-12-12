import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_300 : block 300 = true := by decide +kernel
private theorem block_301 : block 301 = true := by decide +kernel
private theorem block_302 : block 302 = true := by decide +kernel
private theorem block_303 : block 303 = true := by decide +kernel
private theorem block_304 : block 304 = true := by decide +kernel
private theorem block_305 : block 305 = true := by decide +kernel
private theorem block_306 : block 306 = true := by decide +kernel
private theorem block_307 : block 307 = true := by decide +kernel
private theorem block_308 : block 308 = true := by decide +kernel
private theorem block_309 : block 309 = true := by decide +kernel

theorem checked_S030 (b : ℕ) (hl : 300 ≤ b) (hh : b < 310) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 300 ∨ b = 301 ∨ b = 302 ∨ b = 303 ∨ b = 304 ∨ b = 305 ∨ b = 306 ∨ b = 307 ∨ b = 308 ∨ b = 309 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_300
  · exact block_301
  · exact block_302
  · exact block_303
  · exact block_304
  · exact block_305
  · exact block_306
  · exact block_307
  · exact block_308
  · exact block_309

end BFAsymptotic.ExactNode.CachedNode11
