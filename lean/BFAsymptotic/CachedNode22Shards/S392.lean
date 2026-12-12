import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5488 : block 5488 = true := by decide +kernel
private theorem block_5489 : block 5489 = true := by decide +kernel
private theorem block_5490 : block 5490 = true := by decide +kernel
private theorem block_5491 : block 5491 = true := by decide +kernel
private theorem block_5492 : block 5492 = true := by decide +kernel
private theorem block_5493 : block 5493 = true := by decide +kernel
private theorem block_5494 : block 5494 = true := by decide +kernel
private theorem block_5495 : block 5495 = true := by decide +kernel
private theorem block_5496 : block 5496 = true := by decide +kernel
private theorem block_5497 : block 5497 = true := by decide +kernel
private theorem block_5498 : block 5498 = true := by decide +kernel
private theorem block_5499 : block 5499 = true := by decide +kernel
private theorem block_5500 : block 5500 = true := by decide +kernel
private theorem block_5501 : block 5501 = true := by decide +kernel

theorem checked_S392 (b : ℕ) (hl : 5488 ≤ b) (hh : b < 5502) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5488 ∨ b = 5489 ∨ b = 5490 ∨ b = 5491 ∨ b = 5492 ∨ b = 5493 ∨ b = 5494 ∨ b = 5495 ∨ b = 5496 ∨ b = 5497 ∨ b = 5498 ∨ b = 5499 ∨ b = 5500 ∨ b = 5501 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5488
  · exact block_5489
  · exact block_5490
  · exact block_5491
  · exact block_5492
  · exact block_5493
  · exact block_5494
  · exact block_5495
  · exact block_5496
  · exact block_5497
  · exact block_5498
  · exact block_5499
  · exact block_5500
  · exact block_5501

end BFAsymptotic.ExactNode.CachedNode22
