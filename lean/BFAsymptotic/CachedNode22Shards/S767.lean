import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10738 : block 10738 = true := by decide +kernel
private theorem block_10739 : block 10739 = true := by decide +kernel
private theorem block_10740 : block 10740 = true := by decide +kernel
private theorem block_10741 : block 10741 = true := by decide +kernel
private theorem block_10742 : block 10742 = true := by decide +kernel
private theorem block_10743 : block 10743 = true := by decide +kernel
private theorem block_10744 : block 10744 = true := by decide +kernel
private theorem block_10745 : block 10745 = true := by decide +kernel
private theorem block_10746 : block 10746 = true := by decide +kernel
private theorem block_10747 : block 10747 = true := by decide +kernel
private theorem block_10748 : block 10748 = true := by decide +kernel
private theorem block_10749 : block 10749 = true := by decide +kernel
private theorem block_10750 : block 10750 = true := by decide +kernel
private theorem block_10751 : block 10751 = true := by decide +kernel

theorem checked_S767 (b : ℕ) (hl : 10738 ≤ b) (hh : b < 10752) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10738 ∨ b = 10739 ∨ b = 10740 ∨ b = 10741 ∨ b = 10742 ∨ b = 10743 ∨ b = 10744 ∨ b = 10745 ∨ b = 10746 ∨ b = 10747 ∨ b = 10748 ∨ b = 10749 ∨ b = 10750 ∨ b = 10751 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10738
  · exact block_10739
  · exact block_10740
  · exact block_10741
  · exact block_10742
  · exact block_10743
  · exact block_10744
  · exact block_10745
  · exact block_10746
  · exact block_10747
  · exact block_10748
  · exact block_10749
  · exact block_10750
  · exact block_10751

end BFAsymptotic.ExactNode.CachedNode22
