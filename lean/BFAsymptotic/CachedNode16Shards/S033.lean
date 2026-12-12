import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_297 : block 297 = true := by decide +kernel
private theorem block_298 : block 298 = true := by decide +kernel
private theorem block_299 : block 299 = true := by decide +kernel
private theorem block_300 : block 300 = true := by decide +kernel
private theorem block_301 : block 301 = true := by decide +kernel
private theorem block_302 : block 302 = true := by decide +kernel
private theorem block_303 : block 303 = true := by decide +kernel
private theorem block_304 : block 304 = true := by decide +kernel
private theorem block_305 : block 305 = true := by decide +kernel

theorem checked_S033 (b : ℕ) (hl : 297 ≤ b) (hh : b < 306) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 297 ∨ b = 298 ∨ b = 299 ∨ b = 300 ∨ b = 301 ∨ b = 302 ∨ b = 303 ∨ b = 304 ∨ b = 305 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_297
  · exact block_298
  · exact block_299
  · exact block_300
  · exact block_301
  · exact block_302
  · exact block_303
  · exact block_304
  · exact block_305

end BFAsymptotic.ExactNode.CachedNode16
