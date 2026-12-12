import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6818 : block 6818 = true := by decide +kernel
private theorem block_6819 : block 6819 = true := by decide +kernel
private theorem block_6820 : block 6820 = true := by decide +kernel
private theorem block_6821 : block 6821 = true := by decide +kernel
private theorem block_6822 : block 6822 = true := by decide +kernel
private theorem block_6823 : block 6823 = true := by decide +kernel
private theorem block_6824 : block 6824 = true := by decide +kernel
private theorem block_6825 : block 6825 = true := by decide +kernel
private theorem block_6826 : block 6826 = true := by decide +kernel
private theorem block_6827 : block 6827 = true := by decide +kernel
private theorem block_6828 : block 6828 = true := by decide +kernel
private theorem block_6829 : block 6829 = true := by decide +kernel
private theorem block_6830 : block 6830 = true := by decide +kernel
private theorem block_6831 : block 6831 = true := by decide +kernel

theorem checked_S487 (b : ℕ) (hl : 6818 ≤ b) (hh : b < 6832) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6818 ∨ b = 6819 ∨ b = 6820 ∨ b = 6821 ∨ b = 6822 ∨ b = 6823 ∨ b = 6824 ∨ b = 6825 ∨ b = 6826 ∨ b = 6827 ∨ b = 6828 ∨ b = 6829 ∨ b = 6830 ∨ b = 6831 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6818
  · exact block_6819
  · exact block_6820
  · exact block_6821
  · exact block_6822
  · exact block_6823
  · exact block_6824
  · exact block_6825
  · exact block_6826
  · exact block_6827
  · exact block_6828
  · exact block_6829
  · exact block_6830
  · exact block_6831

end BFAsymptotic.ExactNode.CachedNode22
