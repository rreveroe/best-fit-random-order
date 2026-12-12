import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_639 : block 639 = true := by decide +kernel
private theorem block_640 : block 640 = true := by decide +kernel
private theorem block_641 : block 641 = true := by decide +kernel
private theorem block_642 : block 642 = true := by decide +kernel
private theorem block_643 : block 643 = true := by decide +kernel
private theorem block_644 : block 644 = true := by decide +kernel
private theorem block_645 : block 645 = true := by decide +kernel
private theorem block_646 : block 646 = true := by decide +kernel
private theorem block_647 : block 647 = true := by decide +kernel

theorem checked_S071 (b : ℕ) (hl : 639 ≤ b) (hh : b < 648) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 639 ∨ b = 640 ∨ b = 641 ∨ b = 642 ∨ b = 643 ∨ b = 644 ∨ b = 645 ∨ b = 646 ∨ b = 647 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_639
  · exact block_640
  · exact block_641
  · exact block_642
  · exact block_643
  · exact block_644
  · exact block_645
  · exact block_646
  · exact block_647

end BFAsymptotic.ExactNode.CachedNode16
