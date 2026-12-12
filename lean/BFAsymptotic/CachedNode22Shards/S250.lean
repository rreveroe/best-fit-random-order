import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3500 : block 3500 = true := by decide +kernel
private theorem block_3501 : block 3501 = true := by decide +kernel
private theorem block_3502 : block 3502 = true := by decide +kernel
private theorem block_3503 : block 3503 = true := by decide +kernel
private theorem block_3504 : block 3504 = true := by decide +kernel
private theorem block_3505 : block 3505 = true := by decide +kernel
private theorem block_3506 : block 3506 = true := by decide +kernel
private theorem block_3507 : block 3507 = true := by decide +kernel
private theorem block_3508 : block 3508 = true := by decide +kernel
private theorem block_3509 : block 3509 = true := by decide +kernel
private theorem block_3510 : block 3510 = true := by decide +kernel
private theorem block_3511 : block 3511 = true := by decide +kernel
private theorem block_3512 : block 3512 = true := by decide +kernel
private theorem block_3513 : block 3513 = true := by decide +kernel

theorem checked_S250 (b : ℕ) (hl : 3500 ≤ b) (hh : b < 3514) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3500 ∨ b = 3501 ∨ b = 3502 ∨ b = 3503 ∨ b = 3504 ∨ b = 3505 ∨ b = 3506 ∨ b = 3507 ∨ b = 3508 ∨ b = 3509 ∨ b = 3510 ∨ b = 3511 ∨ b = 3512 ∨ b = 3513 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3500
  · exact block_3501
  · exact block_3502
  · exact block_3503
  · exact block_3504
  · exact block_3505
  · exact block_3506
  · exact block_3507
  · exact block_3508
  · exact block_3509
  · exact block_3510
  · exact block_3511
  · exact block_3512
  · exact block_3513

end BFAsymptotic.ExactNode.CachedNode22
