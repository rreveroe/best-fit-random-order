import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7532 : block 7532 = true := by decide +kernel
private theorem block_7533 : block 7533 = true := by decide +kernel
private theorem block_7534 : block 7534 = true := by decide +kernel
private theorem block_7535 : block 7535 = true := by decide +kernel
private theorem block_7536 : block 7536 = true := by decide +kernel
private theorem block_7537 : block 7537 = true := by decide +kernel
private theorem block_7538 : block 7538 = true := by decide +kernel
private theorem block_7539 : block 7539 = true := by decide +kernel
private theorem block_7540 : block 7540 = true := by decide +kernel
private theorem block_7541 : block 7541 = true := by decide +kernel
private theorem block_7542 : block 7542 = true := by decide +kernel
private theorem block_7543 : block 7543 = true := by decide +kernel
private theorem block_7544 : block 7544 = true := by decide +kernel
private theorem block_7545 : block 7545 = true := by decide +kernel

theorem checked_S538 (b : ℕ) (hl : 7532 ≤ b) (hh : b < 7546) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7532 ∨ b = 7533 ∨ b = 7534 ∨ b = 7535 ∨ b = 7536 ∨ b = 7537 ∨ b = 7538 ∨ b = 7539 ∨ b = 7540 ∨ b = 7541 ∨ b = 7542 ∨ b = 7543 ∨ b = 7544 ∨ b = 7545 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7532
  · exact block_7533
  · exact block_7534
  · exact block_7535
  · exact block_7536
  · exact block_7537
  · exact block_7538
  · exact block_7539
  · exact block_7540
  · exact block_7541
  · exact block_7542
  · exact block_7543
  · exact block_7544
  · exact block_7545

end BFAsymptotic.ExactNode.CachedNode22
