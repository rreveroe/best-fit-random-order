import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_294 : block 294 = true := by decide +kernel
private theorem block_295 : block 295 = true := by decide +kernel
private theorem block_296 : block 296 = true := by decide +kernel
private theorem block_297 : block 297 = true := by decide +kernel
private theorem block_298 : block 298 = true := by decide +kernel
private theorem block_299 : block 299 = true := by decide +kernel
private theorem block_300 : block 300 = true := by decide +kernel
private theorem block_301 : block 301 = true := by decide +kernel
private theorem block_302 : block 302 = true := by decide +kernel
private theorem block_303 : block 303 = true := by decide +kernel
private theorem block_304 : block 304 = true := by decide +kernel
private theorem block_305 : block 305 = true := by decide +kernel
private theorem block_306 : block 306 = true := by decide +kernel
private theorem block_307 : block 307 = true := by decide +kernel

theorem checked_S021 (b : ℕ) (hl : 294 ≤ b) (hh : b < 308) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 294 ∨ b = 295 ∨ b = 296 ∨ b = 297 ∨ b = 298 ∨ b = 299 ∨ b = 300 ∨ b = 301 ∨ b = 302 ∨ b = 303 ∨ b = 304 ∨ b = 305 ∨ b = 306 ∨ b = 307 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_294
  · exact block_295
  · exact block_296
  · exact block_297
  · exact block_298
  · exact block_299
  · exact block_300
  · exact block_301
  · exact block_302
  · exact block_303
  · exact block_304
  · exact block_305
  · exact block_306
  · exact block_307

end BFAsymptotic.ExactNode.CachedNode22
