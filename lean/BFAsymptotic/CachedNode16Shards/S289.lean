import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2601 : block 2601 = true := by decide +kernel
private theorem block_2602 : block 2602 = true := by decide +kernel
private theorem block_2603 : block 2603 = true := by decide +kernel
private theorem block_2604 : block 2604 = true := by decide +kernel
private theorem block_2605 : block 2605 = true := by decide +kernel
private theorem block_2606 : block 2606 = true := by decide +kernel
private theorem block_2607 : block 2607 = true := by decide +kernel
private theorem block_2608 : block 2608 = true := by decide +kernel
private theorem block_2609 : block 2609 = true := by decide +kernel

theorem checked_S289 (b : ℕ) (hl : 2601 ≤ b) (hh : b < 2610) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2601 ∨ b = 2602 ∨ b = 2603 ∨ b = 2604 ∨ b = 2605 ∨ b = 2606 ∨ b = 2607 ∨ b = 2608 ∨ b = 2609 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2601
  · exact block_2602
  · exact block_2603
  · exact block_2604
  · exact block_2605
  · exact block_2606
  · exact block_2607
  · exact block_2608
  · exact block_2609

end BFAsymptotic.ExactNode.CachedNode16
