import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5516 : block 5516 = true := by decide +kernel
private theorem block_5517 : block 5517 = true := by decide +kernel
private theorem block_5518 : block 5518 = true := by decide +kernel
private theorem block_5519 : block 5519 = true := by decide +kernel
private theorem block_5520 : block 5520 = true := by decide +kernel
private theorem block_5521 : block 5521 = true := by decide +kernel
private theorem block_5522 : block 5522 = true := by decide +kernel
private theorem block_5523 : block 5523 = true := by decide +kernel
private theorem block_5524 : block 5524 = true := by decide +kernel
private theorem block_5525 : block 5525 = true := by decide +kernel
private theorem block_5526 : block 5526 = true := by decide +kernel
private theorem block_5527 : block 5527 = true := by decide +kernel
private theorem block_5528 : block 5528 = true := by decide +kernel
private theorem block_5529 : block 5529 = true := by decide +kernel

theorem checked_S394 (b : ℕ) (hl : 5516 ≤ b) (hh : b < 5530) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5516 ∨ b = 5517 ∨ b = 5518 ∨ b = 5519 ∨ b = 5520 ∨ b = 5521 ∨ b = 5522 ∨ b = 5523 ∨ b = 5524 ∨ b = 5525 ∨ b = 5526 ∨ b = 5527 ∨ b = 5528 ∨ b = 5529 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5516
  · exact block_5517
  · exact block_5518
  · exact block_5519
  · exact block_5520
  · exact block_5521
  · exact block_5522
  · exact block_5523
  · exact block_5524
  · exact block_5525
  · exact block_5526
  · exact block_5527
  · exact block_5528
  · exact block_5529

end BFAsymptotic.ExactNode.CachedNode22
