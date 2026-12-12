import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7490 : block 7490 = true := by decide +kernel
private theorem block_7491 : block 7491 = true := by decide +kernel
private theorem block_7492 : block 7492 = true := by decide +kernel
private theorem block_7493 : block 7493 = true := by decide +kernel
private theorem block_7494 : block 7494 = true := by decide +kernel
private theorem block_7495 : block 7495 = true := by decide +kernel
private theorem block_7496 : block 7496 = true := by decide +kernel
private theorem block_7497 : block 7497 = true := by decide +kernel
private theorem block_7498 : block 7498 = true := by decide +kernel
private theorem block_7499 : block 7499 = true := by decide +kernel
private theorem block_7500 : block 7500 = true := by decide +kernel
private theorem block_7501 : block 7501 = true := by decide +kernel
private theorem block_7502 : block 7502 = true := by decide +kernel
private theorem block_7503 : block 7503 = true := by decide +kernel

theorem checked_S535 (b : ℕ) (hl : 7490 ≤ b) (hh : b < 7504) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7490 ∨ b = 7491 ∨ b = 7492 ∨ b = 7493 ∨ b = 7494 ∨ b = 7495 ∨ b = 7496 ∨ b = 7497 ∨ b = 7498 ∨ b = 7499 ∨ b = 7500 ∨ b = 7501 ∨ b = 7502 ∨ b = 7503 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7490
  · exact block_7491
  · exact block_7492
  · exact block_7493
  · exact block_7494
  · exact block_7495
  · exact block_7496
  · exact block_7497
  · exact block_7498
  · exact block_7499
  · exact block_7500
  · exact block_7501
  · exact block_7502
  · exact block_7503

end BFAsymptotic.ExactNode.CachedNode22
