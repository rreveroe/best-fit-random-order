import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4392 : block 4392 = true := by decide +kernel
private theorem block_4393 : block 4393 = true := by decide +kernel
private theorem block_4394 : block 4394 = true := by decide +kernel
private theorem block_4395 : block 4395 = true := by decide +kernel
private theorem block_4396 : block 4396 = true := by decide +kernel
private theorem block_4397 : block 4397 = true := by decide +kernel
private theorem block_4398 : block 4398 = true := by decide +kernel
private theorem block_4399 : block 4399 = true := by decide +kernel
private theorem block_4400 : block 4400 = true := by decide +kernel

theorem checked_S488 (b : ℕ) (hl : 4392 ≤ b) (hh : b < 4401) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4392 ∨ b = 4393 ∨ b = 4394 ∨ b = 4395 ∨ b = 4396 ∨ b = 4397 ∨ b = 4398 ∨ b = 4399 ∨ b = 4400 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4392
  · exact block_4393
  · exact block_4394
  · exact block_4395
  · exact block_4396
  · exact block_4397
  · exact block_4398
  · exact block_4399
  · exact block_4400

end BFAsymptotic.ExactNode.CachedNode16
