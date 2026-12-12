import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3357 : block 3357 = true := by decide +kernel
private theorem block_3358 : block 3358 = true := by decide +kernel
private theorem block_3359 : block 3359 = true := by decide +kernel
private theorem block_3360 : block 3360 = true := by decide +kernel
private theorem block_3361 : block 3361 = true := by decide +kernel
private theorem block_3362 : block 3362 = true := by decide +kernel
private theorem block_3363 : block 3363 = true := by decide +kernel
private theorem block_3364 : block 3364 = true := by decide +kernel
private theorem block_3365 : block 3365 = true := by decide +kernel

theorem checked_S373 (b : ℕ) (hl : 3357 ≤ b) (hh : b < 3366) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3357 ∨ b = 3358 ∨ b = 3359 ∨ b = 3360 ∨ b = 3361 ∨ b = 3362 ∨ b = 3363 ∨ b = 3364 ∨ b = 3365 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3357
  · exact block_3358
  · exact block_3359
  · exact block_3360
  · exact block_3361
  · exact block_3362
  · exact block_3363
  · exact block_3364
  · exact block_3365

end BFAsymptotic.ExactNode.CachedNode16
