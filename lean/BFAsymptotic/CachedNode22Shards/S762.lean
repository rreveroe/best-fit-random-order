import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10668 : block 10668 = true := by decide +kernel
private theorem block_10669 : block 10669 = true := by decide +kernel
private theorem block_10670 : block 10670 = true := by decide +kernel
private theorem block_10671 : block 10671 = true := by decide +kernel
private theorem block_10672 : block 10672 = true := by decide +kernel
private theorem block_10673 : block 10673 = true := by decide +kernel
private theorem block_10674 : block 10674 = true := by decide +kernel
private theorem block_10675 : block 10675 = true := by decide +kernel
private theorem block_10676 : block 10676 = true := by decide +kernel
private theorem block_10677 : block 10677 = true := by decide +kernel
private theorem block_10678 : block 10678 = true := by decide +kernel
private theorem block_10679 : block 10679 = true := by decide +kernel
private theorem block_10680 : block 10680 = true := by decide +kernel
private theorem block_10681 : block 10681 = true := by decide +kernel

theorem checked_S762 (b : ℕ) (hl : 10668 ≤ b) (hh : b < 10682) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10668 ∨ b = 10669 ∨ b = 10670 ∨ b = 10671 ∨ b = 10672 ∨ b = 10673 ∨ b = 10674 ∨ b = 10675 ∨ b = 10676 ∨ b = 10677 ∨ b = 10678 ∨ b = 10679 ∨ b = 10680 ∨ b = 10681 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10668
  · exact block_10669
  · exact block_10670
  · exact block_10671
  · exact block_10672
  · exact block_10673
  · exact block_10674
  · exact block_10675
  · exact block_10676
  · exact block_10677
  · exact block_10678
  · exact block_10679
  · exact block_10680
  · exact block_10681

end BFAsymptotic.ExactNode.CachedNode22
