import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6762 : block 6762 = true := by decide +kernel
private theorem block_6763 : block 6763 = true := by decide +kernel
private theorem block_6764 : block 6764 = true := by decide +kernel
private theorem block_6765 : block 6765 = true := by decide +kernel
private theorem block_6766 : block 6766 = true := by decide +kernel
private theorem block_6767 : block 6767 = true := by decide +kernel
private theorem block_6768 : block 6768 = true := by decide +kernel
private theorem block_6769 : block 6769 = true := by decide +kernel
private theorem block_6770 : block 6770 = true := by decide +kernel
private theorem block_6771 : block 6771 = true := by decide +kernel
private theorem block_6772 : block 6772 = true := by decide +kernel
private theorem block_6773 : block 6773 = true := by decide +kernel
private theorem block_6774 : block 6774 = true := by decide +kernel
private theorem block_6775 : block 6775 = true := by decide +kernel

theorem checked_S483 (b : ℕ) (hl : 6762 ≤ b) (hh : b < 6776) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6762 ∨ b = 6763 ∨ b = 6764 ∨ b = 6765 ∨ b = 6766 ∨ b = 6767 ∨ b = 6768 ∨ b = 6769 ∨ b = 6770 ∨ b = 6771 ∨ b = 6772 ∨ b = 6773 ∨ b = 6774 ∨ b = 6775 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6762
  · exact block_6763
  · exact block_6764
  · exact block_6765
  · exact block_6766
  · exact block_6767
  · exact block_6768
  · exact block_6769
  · exact block_6770
  · exact block_6771
  · exact block_6772
  · exact block_6773
  · exact block_6774
  · exact block_6775

end BFAsymptotic.ExactNode.CachedNode22
