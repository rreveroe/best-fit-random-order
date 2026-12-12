import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10752 : block 10752 = true := by decide +kernel
private theorem block_10753 : block 10753 = true := by decide +kernel
private theorem block_10754 : block 10754 = true := by decide +kernel
private theorem block_10755 : block 10755 = true := by decide +kernel
private theorem block_10756 : block 10756 = true := by decide +kernel
private theorem block_10757 : block 10757 = true := by decide +kernel
private theorem block_10758 : block 10758 = true := by decide +kernel
private theorem block_10759 : block 10759 = true := by decide +kernel
private theorem block_10760 : block 10760 = true := by decide +kernel
private theorem block_10761 : block 10761 = true := by decide +kernel
private theorem block_10762 : block 10762 = true := by decide +kernel
private theorem block_10763 : block 10763 = true := by decide +kernel
private theorem block_10764 : block 10764 = true := by decide +kernel
private theorem block_10765 : block 10765 = true := by decide +kernel

theorem checked_S768 (b : ℕ) (hl : 10752 ≤ b) (hh : b < 10766) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10752 ∨ b = 10753 ∨ b = 10754 ∨ b = 10755 ∨ b = 10756 ∨ b = 10757 ∨ b = 10758 ∨ b = 10759 ∨ b = 10760 ∨ b = 10761 ∨ b = 10762 ∨ b = 10763 ∨ b = 10764 ∨ b = 10765 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10752
  · exact block_10753
  · exact block_10754
  · exact block_10755
  · exact block_10756
  · exact block_10757
  · exact block_10758
  · exact block_10759
  · exact block_10760
  · exact block_10761
  · exact block_10762
  · exact block_10763
  · exact block_10764
  · exact block_10765

end BFAsymptotic.ExactNode.CachedNode22
