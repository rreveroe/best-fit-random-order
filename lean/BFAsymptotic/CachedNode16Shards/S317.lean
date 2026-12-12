import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2853 : block 2853 = true := by decide +kernel
private theorem block_2854 : block 2854 = true := by decide +kernel
private theorem block_2855 : block 2855 = true := by decide +kernel
private theorem block_2856 : block 2856 = true := by decide +kernel
private theorem block_2857 : block 2857 = true := by decide +kernel
private theorem block_2858 : block 2858 = true := by decide +kernel
private theorem block_2859 : block 2859 = true := by decide +kernel
private theorem block_2860 : block 2860 = true := by decide +kernel
private theorem block_2861 : block 2861 = true := by decide +kernel

theorem checked_S317 (b : ℕ) (hl : 2853 ≤ b) (hh : b < 2862) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2853 ∨ b = 2854 ∨ b = 2855 ∨ b = 2856 ∨ b = 2857 ∨ b = 2858 ∨ b = 2859 ∨ b = 2860 ∨ b = 2861 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2853
  · exact block_2854
  · exact block_2855
  · exact block_2856
  · exact block_2857
  · exact block_2858
  · exact block_2859
  · exact block_2860
  · exact block_2861

end BFAsymptotic.ExactNode.CachedNode16
