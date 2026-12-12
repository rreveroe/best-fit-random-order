import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_729 : block 729 = true := by decide +kernel
private theorem block_730 : block 730 = true := by decide +kernel
private theorem block_731 : block 731 = true := by decide +kernel
private theorem block_732 : block 732 = true := by decide +kernel
private theorem block_733 : block 733 = true := by decide +kernel
private theorem block_734 : block 734 = true := by decide +kernel
private theorem block_735 : block 735 = true := by decide +kernel
private theorem block_736 : block 736 = true := by decide +kernel
private theorem block_737 : block 737 = true := by decide +kernel

theorem checked_S081 (b : ℕ) (hl : 729 ≤ b) (hh : b < 738) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 729 ∨ b = 730 ∨ b = 731 ∨ b = 732 ∨ b = 733 ∨ b = 734 ∨ b = 735 ∨ b = 736 ∨ b = 737 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_729
  · exact block_730
  · exact block_731
  · exact block_732
  · exact block_733
  · exact block_734
  · exact block_735
  · exact block_736
  · exact block_737

end BFAsymptotic.ExactNode.CachedNode16
