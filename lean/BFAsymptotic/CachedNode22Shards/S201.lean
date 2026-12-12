import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2814 : block 2814 = true := by decide +kernel
private theorem block_2815 : block 2815 = true := by decide +kernel
private theorem block_2816 : block 2816 = true := by decide +kernel
private theorem block_2817 : block 2817 = true := by decide +kernel
private theorem block_2818 : block 2818 = true := by decide +kernel
private theorem block_2819 : block 2819 = true := by decide +kernel
private theorem block_2820 : block 2820 = true := by decide +kernel
private theorem block_2821 : block 2821 = true := by decide +kernel
private theorem block_2822 : block 2822 = true := by decide +kernel
private theorem block_2823 : block 2823 = true := by decide +kernel
private theorem block_2824 : block 2824 = true := by decide +kernel
private theorem block_2825 : block 2825 = true := by decide +kernel
private theorem block_2826 : block 2826 = true := by decide +kernel
private theorem block_2827 : block 2827 = true := by decide +kernel

theorem checked_S201 (b : ℕ) (hl : 2814 ≤ b) (hh : b < 2828) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2814 ∨ b = 2815 ∨ b = 2816 ∨ b = 2817 ∨ b = 2818 ∨ b = 2819 ∨ b = 2820 ∨ b = 2821 ∨ b = 2822 ∨ b = 2823 ∨ b = 2824 ∨ b = 2825 ∨ b = 2826 ∨ b = 2827 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2814
  · exact block_2815
  · exact block_2816
  · exact block_2817
  · exact block_2818
  · exact block_2819
  · exact block_2820
  · exact block_2821
  · exact block_2822
  · exact block_2823
  · exact block_2824
  · exact block_2825
  · exact block_2826
  · exact block_2827

end BFAsymptotic.ExactNode.CachedNode22
