import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_304 : block 304 = true := by decide +kernel
private theorem block_305 : block 305 = true := by decide +kernel
private theorem block_306 : block 306 = true := by decide +kernel
private theorem block_307 : block 307 = true := by decide +kernel
private theorem block_308 : block 308 = true := by decide +kernel
private theorem block_309 : block 309 = true := by decide +kernel
private theorem block_310 : block 310 = true := by decide +kernel
private theorem block_311 : block 311 = true := by decide +kernel

theorem checked_S038 (b : ℕ) (hl : 304 ≤ b) (hh : b < 312) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 304 ∨ b = 305 ∨ b = 306 ∨ b = 307 ∨ b = 308 ∨ b = 309 ∨ b = 310 ∨ b = 311 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_304
  · exact block_305
  · exact block_306
  · exact block_307
  · exact block_308
  · exact block_309
  · exact block_310
  · exact block_311

end BFAsymptotic.ExactNode.CachedNode10
