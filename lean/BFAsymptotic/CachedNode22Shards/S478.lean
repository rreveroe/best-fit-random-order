import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6692 : block 6692 = true := by decide +kernel
private theorem block_6693 : block 6693 = true := by decide +kernel
private theorem block_6694 : block 6694 = true := by decide +kernel
private theorem block_6695 : block 6695 = true := by decide +kernel
private theorem block_6696 : block 6696 = true := by decide +kernel
private theorem block_6697 : block 6697 = true := by decide +kernel
private theorem block_6698 : block 6698 = true := by decide +kernel
private theorem block_6699 : block 6699 = true := by decide +kernel
private theorem block_6700 : block 6700 = true := by decide +kernel
private theorem block_6701 : block 6701 = true := by decide +kernel
private theorem block_6702 : block 6702 = true := by decide +kernel
private theorem block_6703 : block 6703 = true := by decide +kernel
private theorem block_6704 : block 6704 = true := by decide +kernel
private theorem block_6705 : block 6705 = true := by decide +kernel

theorem checked_S478 (b : ℕ) (hl : 6692 ≤ b) (hh : b < 6706) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6692 ∨ b = 6693 ∨ b = 6694 ∨ b = 6695 ∨ b = 6696 ∨ b = 6697 ∨ b = 6698 ∨ b = 6699 ∨ b = 6700 ∨ b = 6701 ∨ b = 6702 ∨ b = 6703 ∨ b = 6704 ∨ b = 6705 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6692
  · exact block_6693
  · exact block_6694
  · exact block_6695
  · exact block_6696
  · exact block_6697
  · exact block_6698
  · exact block_6699
  · exact block_6700
  · exact block_6701
  · exact block_6702
  · exact block_6703
  · exact block_6704
  · exact block_6705

end BFAsymptotic.ExactNode.CachedNode22
