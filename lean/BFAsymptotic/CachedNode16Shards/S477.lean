import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4293 : block 4293 = true := by decide +kernel
private theorem block_4294 : block 4294 = true := by decide +kernel
private theorem block_4295 : block 4295 = true := by decide +kernel
private theorem block_4296 : block 4296 = true := by decide +kernel
private theorem block_4297 : block 4297 = true := by decide +kernel
private theorem block_4298 : block 4298 = true := by decide +kernel
private theorem block_4299 : block 4299 = true := by decide +kernel
private theorem block_4300 : block 4300 = true := by decide +kernel
private theorem block_4301 : block 4301 = true := by decide +kernel

theorem checked_S477 (b : ℕ) (hl : 4293 ≤ b) (hh : b < 4302) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4293 ∨ b = 4294 ∨ b = 4295 ∨ b = 4296 ∨ b = 4297 ∨ b = 4298 ∨ b = 4299 ∨ b = 4300 ∨ b = 4301 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4293
  · exact block_4294
  · exact block_4295
  · exact block_4296
  · exact block_4297
  · exact block_4298
  · exact block_4299
  · exact block_4300
  · exact block_4301

end BFAsymptotic.ExactNode.CachedNode16
