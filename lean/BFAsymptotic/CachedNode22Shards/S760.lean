import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10640 : block 10640 = true := by decide +kernel
private theorem block_10641 : block 10641 = true := by decide +kernel
private theorem block_10642 : block 10642 = true := by decide +kernel
private theorem block_10643 : block 10643 = true := by decide +kernel
private theorem block_10644 : block 10644 = true := by decide +kernel
private theorem block_10645 : block 10645 = true := by decide +kernel
private theorem block_10646 : block 10646 = true := by decide +kernel
private theorem block_10647 : block 10647 = true := by decide +kernel
private theorem block_10648 : block 10648 = true := by decide +kernel
private theorem block_10649 : block 10649 = true := by decide +kernel
private theorem block_10650 : block 10650 = true := by decide +kernel
private theorem block_10651 : block 10651 = true := by decide +kernel
private theorem block_10652 : block 10652 = true := by decide +kernel
private theorem block_10653 : block 10653 = true := by decide +kernel

theorem checked_S760 (b : ℕ) (hl : 10640 ≤ b) (hh : b < 10654) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10640 ∨ b = 10641 ∨ b = 10642 ∨ b = 10643 ∨ b = 10644 ∨ b = 10645 ∨ b = 10646 ∨ b = 10647 ∨ b = 10648 ∨ b = 10649 ∨ b = 10650 ∨ b = 10651 ∨ b = 10652 ∨ b = 10653 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10640
  · exact block_10641
  · exact block_10642
  · exact block_10643
  · exact block_10644
  · exact block_10645
  · exact block_10646
  · exact block_10647
  · exact block_10648
  · exact block_10649
  · exact block_10650
  · exact block_10651
  · exact block_10652
  · exact block_10653

end BFAsymptotic.ExactNode.CachedNode22
