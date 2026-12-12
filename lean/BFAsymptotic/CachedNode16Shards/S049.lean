import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_441 : block 441 = true := by decide +kernel
private theorem block_442 : block 442 = true := by decide +kernel
private theorem block_443 : block 443 = true := by decide +kernel
private theorem block_444 : block 444 = true := by decide +kernel
private theorem block_445 : block 445 = true := by decide +kernel
private theorem block_446 : block 446 = true := by decide +kernel
private theorem block_447 : block 447 = true := by decide +kernel
private theorem block_448 : block 448 = true := by decide +kernel
private theorem block_449 : block 449 = true := by decide +kernel

theorem checked_S049 (b : ℕ) (hl : 441 ≤ b) (hh : b < 450) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 441 ∨ b = 442 ∨ b = 443 ∨ b = 444 ∨ b = 445 ∨ b = 446 ∨ b = 447 ∨ b = 448 ∨ b = 449 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_441
  · exact block_442
  · exact block_443
  · exact block_444
  · exact block_445
  · exact block_446
  · exact block_447
  · exact block_448
  · exact block_449

end BFAsymptotic.ExactNode.CachedNode16
