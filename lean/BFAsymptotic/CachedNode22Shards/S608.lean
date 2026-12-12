import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8512 : block 8512 = true := by decide +kernel
private theorem block_8513 : block 8513 = true := by decide +kernel
private theorem block_8514 : block 8514 = true := by decide +kernel
private theorem block_8515 : block 8515 = true := by decide +kernel
private theorem block_8516 : block 8516 = true := by decide +kernel
private theorem block_8517 : block 8517 = true := by decide +kernel
private theorem block_8518 : block 8518 = true := by decide +kernel
private theorem block_8519 : block 8519 = true := by decide +kernel
private theorem block_8520 : block 8520 = true := by decide +kernel
private theorem block_8521 : block 8521 = true := by decide +kernel
private theorem block_8522 : block 8522 = true := by decide +kernel
private theorem block_8523 : block 8523 = true := by decide +kernel
private theorem block_8524 : block 8524 = true := by decide +kernel
private theorem block_8525 : block 8525 = true := by decide +kernel

theorem checked_S608 (b : ℕ) (hl : 8512 ≤ b) (hh : b < 8526) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8512 ∨ b = 8513 ∨ b = 8514 ∨ b = 8515 ∨ b = 8516 ∨ b = 8517 ∨ b = 8518 ∨ b = 8519 ∨ b = 8520 ∨ b = 8521 ∨ b = 8522 ∨ b = 8523 ∨ b = 8524 ∨ b = 8525 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8512
  · exact block_8513
  · exact block_8514
  · exact block_8515
  · exact block_8516
  · exact block_8517
  · exact block_8518
  · exact block_8519
  · exact block_8520
  · exact block_8521
  · exact block_8522
  · exact block_8523
  · exact block_8524
  · exact block_8525

end BFAsymptotic.ExactNode.CachedNode22
