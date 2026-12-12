import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8638 : block 8638 = true := by decide +kernel
private theorem block_8639 : block 8639 = true := by decide +kernel
private theorem block_8640 : block 8640 = true := by decide +kernel
private theorem block_8641 : block 8641 = true := by decide +kernel
private theorem block_8642 : block 8642 = true := by decide +kernel
private theorem block_8643 : block 8643 = true := by decide +kernel
private theorem block_8644 : block 8644 = true := by decide +kernel
private theorem block_8645 : block 8645 = true := by decide +kernel
private theorem block_8646 : block 8646 = true := by decide +kernel
private theorem block_8647 : block 8647 = true := by decide +kernel
private theorem block_8648 : block 8648 = true := by decide +kernel
private theorem block_8649 : block 8649 = true := by decide +kernel
private theorem block_8650 : block 8650 = true := by decide +kernel
private theorem block_8651 : block 8651 = true := by decide +kernel

theorem checked_S617 (b : ℕ) (hl : 8638 ≤ b) (hh : b < 8652) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8638 ∨ b = 8639 ∨ b = 8640 ∨ b = 8641 ∨ b = 8642 ∨ b = 8643 ∨ b = 8644 ∨ b = 8645 ∨ b = 8646 ∨ b = 8647 ∨ b = 8648 ∨ b = 8649 ∨ b = 8650 ∨ b = 8651 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8638
  · exact block_8639
  · exact block_8640
  · exact block_8641
  · exact block_8642
  · exact block_8643
  · exact block_8644
  · exact block_8645
  · exact block_8646
  · exact block_8647
  · exact block_8648
  · exact block_8649
  · exact block_8650
  · exact block_8651

end BFAsymptotic.ExactNode.CachedNode22
