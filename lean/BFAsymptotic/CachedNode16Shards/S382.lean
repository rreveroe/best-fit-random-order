import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3438 : block 3438 = true := by decide +kernel
private theorem block_3439 : block 3439 = true := by decide +kernel
private theorem block_3440 : block 3440 = true := by decide +kernel
private theorem block_3441 : block 3441 = true := by decide +kernel
private theorem block_3442 : block 3442 = true := by decide +kernel
private theorem block_3443 : block 3443 = true := by decide +kernel
private theorem block_3444 : block 3444 = true := by decide +kernel
private theorem block_3445 : block 3445 = true := by decide +kernel
private theorem block_3446 : block 3446 = true := by decide +kernel

theorem checked_S382 (b : ℕ) (hl : 3438 ≤ b) (hh : b < 3447) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3438 ∨ b = 3439 ∨ b = 3440 ∨ b = 3441 ∨ b = 3442 ∨ b = 3443 ∨ b = 3444 ∨ b = 3445 ∨ b = 3446 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3438
  · exact block_3439
  · exact block_3440
  · exact block_3441
  · exact block_3442
  · exact block_3443
  · exact block_3444
  · exact block_3445
  · exact block_3446

end BFAsymptotic.ExactNode.CachedNode16
