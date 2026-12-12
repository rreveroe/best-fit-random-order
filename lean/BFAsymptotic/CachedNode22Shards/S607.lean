import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8498 : block 8498 = true := by decide +kernel
private theorem block_8499 : block 8499 = true := by decide +kernel
private theorem block_8500 : block 8500 = true := by decide +kernel
private theorem block_8501 : block 8501 = true := by decide +kernel
private theorem block_8502 : block 8502 = true := by decide +kernel
private theorem block_8503 : block 8503 = true := by decide +kernel
private theorem block_8504 : block 8504 = true := by decide +kernel
private theorem block_8505 : block 8505 = true := by decide +kernel
private theorem block_8506 : block 8506 = true := by decide +kernel
private theorem block_8507 : block 8507 = true := by decide +kernel
private theorem block_8508 : block 8508 = true := by decide +kernel
private theorem block_8509 : block 8509 = true := by decide +kernel
private theorem block_8510 : block 8510 = true := by decide +kernel
private theorem block_8511 : block 8511 = true := by decide +kernel

theorem checked_S607 (b : ℕ) (hl : 8498 ≤ b) (hh : b < 8512) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8498 ∨ b = 8499 ∨ b = 8500 ∨ b = 8501 ∨ b = 8502 ∨ b = 8503 ∨ b = 8504 ∨ b = 8505 ∨ b = 8506 ∨ b = 8507 ∨ b = 8508 ∨ b = 8509 ∨ b = 8510 ∨ b = 8511 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8498
  · exact block_8499
  · exact block_8500
  · exact block_8501
  · exact block_8502
  · exact block_8503
  · exact block_8504
  · exact block_8505
  · exact block_8506
  · exact block_8507
  · exact block_8508
  · exact block_8509
  · exact block_8510
  · exact block_8511

end BFAsymptotic.ExactNode.CachedNode22
