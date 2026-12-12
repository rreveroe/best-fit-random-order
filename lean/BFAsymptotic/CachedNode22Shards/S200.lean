import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2800 : block 2800 = true := by decide +kernel
private theorem block_2801 : block 2801 = true := by decide +kernel
private theorem block_2802 : block 2802 = true := by decide +kernel
private theorem block_2803 : block 2803 = true := by decide +kernel
private theorem block_2804 : block 2804 = true := by decide +kernel
private theorem block_2805 : block 2805 = true := by decide +kernel
private theorem block_2806 : block 2806 = true := by decide +kernel
private theorem block_2807 : block 2807 = true := by decide +kernel
private theorem block_2808 : block 2808 = true := by decide +kernel
private theorem block_2809 : block 2809 = true := by decide +kernel
private theorem block_2810 : block 2810 = true := by decide +kernel
private theorem block_2811 : block 2811 = true := by decide +kernel
private theorem block_2812 : block 2812 = true := by decide +kernel
private theorem block_2813 : block 2813 = true := by decide +kernel

theorem checked_S200 (b : ℕ) (hl : 2800 ≤ b) (hh : b < 2814) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2800 ∨ b = 2801 ∨ b = 2802 ∨ b = 2803 ∨ b = 2804 ∨ b = 2805 ∨ b = 2806 ∨ b = 2807 ∨ b = 2808 ∨ b = 2809 ∨ b = 2810 ∨ b = 2811 ∨ b = 2812 ∨ b = 2813 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2800
  · exact block_2801
  · exact block_2802
  · exact block_2803
  · exact block_2804
  · exact block_2805
  · exact block_2806
  · exact block_2807
  · exact block_2808
  · exact block_2809
  · exact block_2810
  · exact block_2811
  · exact block_2812
  · exact block_2813

end BFAsymptotic.ExactNode.CachedNode22
