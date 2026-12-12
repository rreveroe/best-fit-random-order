import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2856 : block 2856 = true := by decide +kernel
private theorem block_2857 : block 2857 = true := by decide +kernel
private theorem block_2858 : block 2858 = true := by decide +kernel
private theorem block_2859 : block 2859 = true := by decide +kernel
private theorem block_2860 : block 2860 = true := by decide +kernel
private theorem block_2861 : block 2861 = true := by decide +kernel
private theorem block_2862 : block 2862 = true := by decide +kernel
private theorem block_2863 : block 2863 = true := by decide +kernel
private theorem block_2864 : block 2864 = true := by decide +kernel
private theorem block_2865 : block 2865 = true := by decide +kernel
private theorem block_2866 : block 2866 = true := by decide +kernel
private theorem block_2867 : block 2867 = true := by decide +kernel
private theorem block_2868 : block 2868 = true := by decide +kernel
private theorem block_2869 : block 2869 = true := by decide +kernel

theorem checked_S204 (b : ℕ) (hl : 2856 ≤ b) (hh : b < 2870) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2856 ∨ b = 2857 ∨ b = 2858 ∨ b = 2859 ∨ b = 2860 ∨ b = 2861 ∨ b = 2862 ∨ b = 2863 ∨ b = 2864 ∨ b = 2865 ∨ b = 2866 ∨ b = 2867 ∨ b = 2868 ∨ b = 2869 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2856
  · exact block_2857
  · exact block_2858
  · exact block_2859
  · exact block_2860
  · exact block_2861
  · exact block_2862
  · exact block_2863
  · exact block_2864
  · exact block_2865
  · exact block_2866
  · exact block_2867
  · exact block_2868
  · exact block_2869

end BFAsymptotic.ExactNode.CachedNode22
