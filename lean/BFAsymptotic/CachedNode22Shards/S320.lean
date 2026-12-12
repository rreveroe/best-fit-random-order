import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4480 : block 4480 = true := by decide +kernel
private theorem block_4481 : block 4481 = true := by decide +kernel
private theorem block_4482 : block 4482 = true := by decide +kernel
private theorem block_4483 : block 4483 = true := by decide +kernel
private theorem block_4484 : block 4484 = true := by decide +kernel
private theorem block_4485 : block 4485 = true := by decide +kernel
private theorem block_4486 : block 4486 = true := by decide +kernel
private theorem block_4487 : block 4487 = true := by decide +kernel
private theorem block_4488 : block 4488 = true := by decide +kernel
private theorem block_4489 : block 4489 = true := by decide +kernel
private theorem block_4490 : block 4490 = true := by decide +kernel
private theorem block_4491 : block 4491 = true := by decide +kernel
private theorem block_4492 : block 4492 = true := by decide +kernel
private theorem block_4493 : block 4493 = true := by decide +kernel

theorem checked_S320 (b : ℕ) (hl : 4480 ≤ b) (hh : b < 4494) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4480 ∨ b = 4481 ∨ b = 4482 ∨ b = 4483 ∨ b = 4484 ∨ b = 4485 ∨ b = 4486 ∨ b = 4487 ∨ b = 4488 ∨ b = 4489 ∨ b = 4490 ∨ b = 4491 ∨ b = 4492 ∨ b = 4493 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4480
  · exact block_4481
  · exact block_4482
  · exact block_4483
  · exact block_4484
  · exact block_4485
  · exact block_4486
  · exact block_4487
  · exact block_4488
  · exact block_4489
  · exact block_4490
  · exact block_4491
  · exact block_4492
  · exact block_4493

end BFAsymptotic.ExactNode.CachedNode22
