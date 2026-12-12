import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8736 : block 8736 = true := by decide +kernel
private theorem block_8737 : block 8737 = true := by decide +kernel
private theorem block_8738 : block 8738 = true := by decide +kernel
private theorem block_8739 : block 8739 = true := by decide +kernel
private theorem block_8740 : block 8740 = true := by decide +kernel
private theorem block_8741 : block 8741 = true := by decide +kernel
private theorem block_8742 : block 8742 = true := by decide +kernel
private theorem block_8743 : block 8743 = true := by decide +kernel
private theorem block_8744 : block 8744 = true := by decide +kernel
private theorem block_8745 : block 8745 = true := by decide +kernel
private theorem block_8746 : block 8746 = true := by decide +kernel
private theorem block_8747 : block 8747 = true := by decide +kernel
private theorem block_8748 : block 8748 = true := by decide +kernel
private theorem block_8749 : block 8749 = true := by decide +kernel

theorem checked_S624 (b : ℕ) (hl : 8736 ≤ b) (hh : b < 8750) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8736 ∨ b = 8737 ∨ b = 8738 ∨ b = 8739 ∨ b = 8740 ∨ b = 8741 ∨ b = 8742 ∨ b = 8743 ∨ b = 8744 ∨ b = 8745 ∨ b = 8746 ∨ b = 8747 ∨ b = 8748 ∨ b = 8749 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8736
  · exact block_8737
  · exact block_8738
  · exact block_8739
  · exact block_8740
  · exact block_8741
  · exact block_8742
  · exact block_8743
  · exact block_8744
  · exact block_8745
  · exact block_8746
  · exact block_8747
  · exact block_8748
  · exact block_8749

end BFAsymptotic.ExactNode.CachedNode22
