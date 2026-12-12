import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2871 : block 2871 = true := by decide +kernel
private theorem block_2872 : block 2872 = true := by decide +kernel
private theorem block_2873 : block 2873 = true := by decide +kernel
private theorem block_2874 : block 2874 = true := by decide +kernel
private theorem block_2875 : block 2875 = true := by decide +kernel
private theorem block_2876 : block 2876 = true := by decide +kernel
private theorem block_2877 : block 2877 = true := by decide +kernel
private theorem block_2878 : block 2878 = true := by decide +kernel
private theorem block_2879 : block 2879 = true := by decide +kernel

theorem checked_S319 (b : ℕ) (hl : 2871 ≤ b) (hh : b < 2880) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2871 ∨ b = 2872 ∨ b = 2873 ∨ b = 2874 ∨ b = 2875 ∨ b = 2876 ∨ b = 2877 ∨ b = 2878 ∨ b = 2879 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2871
  · exact block_2872
  · exact block_2873
  · exact block_2874
  · exact block_2875
  · exact block_2876
  · exact block_2877
  · exact block_2878
  · exact block_2879

end BFAsymptotic.ExactNode.CachedNode16
