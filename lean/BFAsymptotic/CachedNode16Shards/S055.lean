import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_495 : block 495 = true := by decide +kernel
private theorem block_496 : block 496 = true := by decide +kernel
private theorem block_497 : block 497 = true := by decide +kernel
private theorem block_498 : block 498 = true := by decide +kernel
private theorem block_499 : block 499 = true := by decide +kernel
private theorem block_500 : block 500 = true := by decide +kernel
private theorem block_501 : block 501 = true := by decide +kernel
private theorem block_502 : block 502 = true := by decide +kernel
private theorem block_503 : block 503 = true := by decide +kernel

theorem checked_S055 (b : ℕ) (hl : 495 ≤ b) (hh : b < 504) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 495 ∨ b = 496 ∨ b = 497 ∨ b = 498 ∨ b = 499 ∨ b = 500 ∨ b = 501 ∨ b = 502 ∨ b = 503 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_495
  · exact block_496
  · exact block_497
  · exact block_498
  · exact block_499
  · exact block_500
  · exact block_501
  · exact block_502
  · exact block_503

end BFAsymptotic.ExactNode.CachedNode16
