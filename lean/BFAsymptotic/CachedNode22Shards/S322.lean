import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4508 : block 4508 = true := by decide +kernel
private theorem block_4509 : block 4509 = true := by decide +kernel
private theorem block_4510 : block 4510 = true := by decide +kernel
private theorem block_4511 : block 4511 = true := by decide +kernel
private theorem block_4512 : block 4512 = true := by decide +kernel
private theorem block_4513 : block 4513 = true := by decide +kernel
private theorem block_4514 : block 4514 = true := by decide +kernel
private theorem block_4515 : block 4515 = true := by decide +kernel
private theorem block_4516 : block 4516 = true := by decide +kernel
private theorem block_4517 : block 4517 = true := by decide +kernel
private theorem block_4518 : block 4518 = true := by decide +kernel
private theorem block_4519 : block 4519 = true := by decide +kernel
private theorem block_4520 : block 4520 = true := by decide +kernel
private theorem block_4521 : block 4521 = true := by decide +kernel

theorem checked_S322 (b : ℕ) (hl : 4508 ≤ b) (hh : b < 4522) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4508 ∨ b = 4509 ∨ b = 4510 ∨ b = 4511 ∨ b = 4512 ∨ b = 4513 ∨ b = 4514 ∨ b = 4515 ∨ b = 4516 ∨ b = 4517 ∨ b = 4518 ∨ b = 4519 ∨ b = 4520 ∨ b = 4521 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4508
  · exact block_4509
  · exact block_4510
  · exact block_4511
  · exact block_4512
  · exact block_4513
  · exact block_4514
  · exact block_4515
  · exact block_4516
  · exact block_4517
  · exact block_4518
  · exact block_4519
  · exact block_4520
  · exact block_4521

end BFAsymptotic.ExactNode.CachedNode22
