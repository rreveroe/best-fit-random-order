import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_306 : block 306 = true := by decide +kernel
private theorem block_307 : block 307 = true := by decide +kernel
private theorem block_308 : block 308 = true := by decide +kernel
private theorem block_309 : block 309 = true := by decide +kernel
private theorem block_310 : block 310 = true := by decide +kernel
private theorem block_311 : block 311 = true := by decide +kernel
private theorem block_312 : block 312 = true := by decide +kernel
private theorem block_313 : block 313 = true := by decide +kernel
private theorem block_314 : block 314 = true := by decide +kernel

theorem checked_S034 (b : ℕ) (hl : 306 ≤ b) (hh : b < 315) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 306 ∨ b = 307 ∨ b = 308 ∨ b = 309 ∨ b = 310 ∨ b = 311 ∨ b = 312 ∨ b = 313 ∨ b = 314 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_306
  · exact block_307
  · exact block_308
  · exact block_309
  · exact block_310
  · exact block_311
  · exact block_312
  · exact block_313
  · exact block_314

end BFAsymptotic.ExactNode.CachedNode16
