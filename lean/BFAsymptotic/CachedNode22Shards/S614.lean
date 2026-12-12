import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8596 : block 8596 = true := by decide +kernel
private theorem block_8597 : block 8597 = true := by decide +kernel
private theorem block_8598 : block 8598 = true := by decide +kernel
private theorem block_8599 : block 8599 = true := by decide +kernel
private theorem block_8600 : block 8600 = true := by decide +kernel
private theorem block_8601 : block 8601 = true := by decide +kernel
private theorem block_8602 : block 8602 = true := by decide +kernel
private theorem block_8603 : block 8603 = true := by decide +kernel
private theorem block_8604 : block 8604 = true := by decide +kernel
private theorem block_8605 : block 8605 = true := by decide +kernel
private theorem block_8606 : block 8606 = true := by decide +kernel
private theorem block_8607 : block 8607 = true := by decide +kernel
private theorem block_8608 : block 8608 = true := by decide +kernel
private theorem block_8609 : block 8609 = true := by decide +kernel

theorem checked_S614 (b : ℕ) (hl : 8596 ≤ b) (hh : b < 8610) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8596 ∨ b = 8597 ∨ b = 8598 ∨ b = 8599 ∨ b = 8600 ∨ b = 8601 ∨ b = 8602 ∨ b = 8603 ∨ b = 8604 ∨ b = 8605 ∨ b = 8606 ∨ b = 8607 ∨ b = 8608 ∨ b = 8609 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8596
  · exact block_8597
  · exact block_8598
  · exact block_8599
  · exact block_8600
  · exact block_8601
  · exact block_8602
  · exact block_8603
  · exact block_8604
  · exact block_8605
  · exact block_8606
  · exact block_8607
  · exact block_8608
  · exact block_8609

end BFAsymptotic.ExactNode.CachedNode22
