import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8820 : block 8820 = true := by decide +kernel
private theorem block_8821 : block 8821 = true := by decide +kernel
private theorem block_8822 : block 8822 = true := by decide +kernel
private theorem block_8823 : block 8823 = true := by decide +kernel
private theorem block_8824 : block 8824 = true := by decide +kernel
private theorem block_8825 : block 8825 = true := by decide +kernel
private theorem block_8826 : block 8826 = true := by decide +kernel
private theorem block_8827 : block 8827 = true := by decide +kernel
private theorem block_8828 : block 8828 = true := by decide +kernel
private theorem block_8829 : block 8829 = true := by decide +kernel
private theorem block_8830 : block 8830 = true := by decide +kernel
private theorem block_8831 : block 8831 = true := by decide +kernel
private theorem block_8832 : block 8832 = true := by decide +kernel
private theorem block_8833 : block 8833 = true := by decide +kernel

theorem checked_S630 (b : ℕ) (hl : 8820 ≤ b) (hh : b < 8834) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8820 ∨ b = 8821 ∨ b = 8822 ∨ b = 8823 ∨ b = 8824 ∨ b = 8825 ∨ b = 8826 ∨ b = 8827 ∨ b = 8828 ∨ b = 8829 ∨ b = 8830 ∨ b = 8831 ∨ b = 8832 ∨ b = 8833 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8820
  · exact block_8821
  · exact block_8822
  · exact block_8823
  · exact block_8824
  · exact block_8825
  · exact block_8826
  · exact block_8827
  · exact block_8828
  · exact block_8829
  · exact block_8830
  · exact block_8831
  · exact block_8832
  · exact block_8833

end BFAsymptotic.ExactNode.CachedNode22
