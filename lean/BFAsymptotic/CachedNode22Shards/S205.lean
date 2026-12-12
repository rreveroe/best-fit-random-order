import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2870 : block 2870 = true := by decide +kernel
private theorem block_2871 : block 2871 = true := by decide +kernel
private theorem block_2872 : block 2872 = true := by decide +kernel
private theorem block_2873 : block 2873 = true := by decide +kernel
private theorem block_2874 : block 2874 = true := by decide +kernel
private theorem block_2875 : block 2875 = true := by decide +kernel
private theorem block_2876 : block 2876 = true := by decide +kernel
private theorem block_2877 : block 2877 = true := by decide +kernel
private theorem block_2878 : block 2878 = true := by decide +kernel
private theorem block_2879 : block 2879 = true := by decide +kernel
private theorem block_2880 : block 2880 = true := by decide +kernel
private theorem block_2881 : block 2881 = true := by decide +kernel
private theorem block_2882 : block 2882 = true := by decide +kernel
private theorem block_2883 : block 2883 = true := by decide +kernel

theorem checked_S205 (b : ℕ) (hl : 2870 ≤ b) (hh : b < 2884) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2870 ∨ b = 2871 ∨ b = 2872 ∨ b = 2873 ∨ b = 2874 ∨ b = 2875 ∨ b = 2876 ∨ b = 2877 ∨ b = 2878 ∨ b = 2879 ∨ b = 2880 ∨ b = 2881 ∨ b = 2882 ∨ b = 2883 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2870
  · exact block_2871
  · exact block_2872
  · exact block_2873
  · exact block_2874
  · exact block_2875
  · exact block_2876
  · exact block_2877
  · exact block_2878
  · exact block_2879
  · exact block_2880
  · exact block_2881
  · exact block_2882
  · exact block_2883

end BFAsymptotic.ExactNode.CachedNode22
