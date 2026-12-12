import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4494 : block 4494 = true := by decide +kernel
private theorem block_4495 : block 4495 = true := by decide +kernel
private theorem block_4496 : block 4496 = true := by decide +kernel
private theorem block_4497 : block 4497 = true := by decide +kernel
private theorem block_4498 : block 4498 = true := by decide +kernel
private theorem block_4499 : block 4499 = true := by decide +kernel
private theorem block_4500 : block 4500 = true := by decide +kernel
private theorem block_4501 : block 4501 = true := by decide +kernel
private theorem block_4502 : block 4502 = true := by decide +kernel
private theorem block_4503 : block 4503 = true := by decide +kernel
private theorem block_4504 : block 4504 = true := by decide +kernel
private theorem block_4505 : block 4505 = true := by decide +kernel
private theorem block_4506 : block 4506 = true := by decide +kernel
private theorem block_4507 : block 4507 = true := by decide +kernel

theorem checked_S321 (b : ℕ) (hl : 4494 ≤ b) (hh : b < 4508) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4494 ∨ b = 4495 ∨ b = 4496 ∨ b = 4497 ∨ b = 4498 ∨ b = 4499 ∨ b = 4500 ∨ b = 4501 ∨ b = 4502 ∨ b = 4503 ∨ b = 4504 ∨ b = 4505 ∨ b = 4506 ∨ b = 4507 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4494
  · exact block_4495
  · exact block_4496
  · exact block_4497
  · exact block_4498
  · exact block_4499
  · exact block_4500
  · exact block_4501
  · exact block_4502
  · exact block_4503
  · exact block_4504
  · exact block_4505
  · exact block_4506
  · exact block_4507

end BFAsymptotic.ExactNode.CachedNode22
