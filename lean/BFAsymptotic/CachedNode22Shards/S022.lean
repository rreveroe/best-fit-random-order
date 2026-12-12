import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_308 : block 308 = true := by decide +kernel
private theorem block_309 : block 309 = true := by decide +kernel
private theorem block_310 : block 310 = true := by decide +kernel
private theorem block_311 : block 311 = true := by decide +kernel
private theorem block_312 : block 312 = true := by decide +kernel
private theorem block_313 : block 313 = true := by decide +kernel
private theorem block_314 : block 314 = true := by decide +kernel
private theorem block_315 : block 315 = true := by decide +kernel
private theorem block_316 : block 316 = true := by decide +kernel
private theorem block_317 : block 317 = true := by decide +kernel
private theorem block_318 : block 318 = true := by decide +kernel
private theorem block_319 : block 319 = true := by decide +kernel
private theorem block_320 : block 320 = true := by decide +kernel
private theorem block_321 : block 321 = true := by decide +kernel

theorem checked_S022 (b : ℕ) (hl : 308 ≤ b) (hh : b < 322) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 308 ∨ b = 309 ∨ b = 310 ∨ b = 311 ∨ b = 312 ∨ b = 313 ∨ b = 314 ∨ b = 315 ∨ b = 316 ∨ b = 317 ∨ b = 318 ∨ b = 319 ∨ b = 320 ∨ b = 321 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_308
  · exact block_309
  · exact block_310
  · exact block_311
  · exact block_312
  · exact block_313
  · exact block_314
  · exact block_315
  · exact block_316
  · exact block_317
  · exact block_318
  · exact block_319
  · exact block_320
  · exact block_321

end BFAsymptotic.ExactNode.CachedNode22
