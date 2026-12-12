import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7742 : block 7742 = true := by decide +kernel
private theorem block_7743 : block 7743 = true := by decide +kernel
private theorem block_7744 : block 7744 = true := by decide +kernel
private theorem block_7745 : block 7745 = true := by decide +kernel
private theorem block_7746 : block 7746 = true := by decide +kernel
private theorem block_7747 : block 7747 = true := by decide +kernel
private theorem block_7748 : block 7748 = true := by decide +kernel
private theorem block_7749 : block 7749 = true := by decide +kernel
private theorem block_7750 : block 7750 = true := by decide +kernel
private theorem block_7751 : block 7751 = true := by decide +kernel
private theorem block_7752 : block 7752 = true := by decide +kernel
private theorem block_7753 : block 7753 = true := by decide +kernel
private theorem block_7754 : block 7754 = true := by decide +kernel
private theorem block_7755 : block 7755 = true := by decide +kernel

theorem checked_S553 (b : ℕ) (hl : 7742 ≤ b) (hh : b < 7756) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7742 ∨ b = 7743 ∨ b = 7744 ∨ b = 7745 ∨ b = 7746 ∨ b = 7747 ∨ b = 7748 ∨ b = 7749 ∨ b = 7750 ∨ b = 7751 ∨ b = 7752 ∨ b = 7753 ∨ b = 7754 ∨ b = 7755 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7742
  · exact block_7743
  · exact block_7744
  · exact block_7745
  · exact block_7746
  · exact block_7747
  · exact block_7748
  · exact block_7749
  · exact block_7750
  · exact block_7751
  · exact block_7752
  · exact block_7753
  · exact block_7754
  · exact block_7755

end BFAsymptotic.ExactNode.CachedNode22
