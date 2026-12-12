import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2817 : block 2817 = true := by decide +kernel
private theorem block_2818 : block 2818 = true := by decide +kernel
private theorem block_2819 : block 2819 = true := by decide +kernel
private theorem block_2820 : block 2820 = true := by decide +kernel
private theorem block_2821 : block 2821 = true := by decide +kernel
private theorem block_2822 : block 2822 = true := by decide +kernel
private theorem block_2823 : block 2823 = true := by decide +kernel
private theorem block_2824 : block 2824 = true := by decide +kernel
private theorem block_2825 : block 2825 = true := by decide +kernel

theorem checked_S313 (b : ℕ) (hl : 2817 ≤ b) (hh : b < 2826) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2817 ∨ b = 2818 ∨ b = 2819 ∨ b = 2820 ∨ b = 2821 ∨ b = 2822 ∨ b = 2823 ∨ b = 2824 ∨ b = 2825 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2817
  · exact block_2818
  · exact block_2819
  · exact block_2820
  · exact block_2821
  · exact block_2822
  · exact block_2823
  · exact block_2824
  · exact block_2825

end BFAsymptotic.ExactNode.CachedNode16
