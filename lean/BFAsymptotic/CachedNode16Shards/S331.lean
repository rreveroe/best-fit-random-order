import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2979 : block 2979 = true := by decide +kernel
private theorem block_2980 : block 2980 = true := by decide +kernel
private theorem block_2981 : block 2981 = true := by decide +kernel
private theorem block_2982 : block 2982 = true := by decide +kernel
private theorem block_2983 : block 2983 = true := by decide +kernel
private theorem block_2984 : block 2984 = true := by decide +kernel
private theorem block_2985 : block 2985 = true := by decide +kernel
private theorem block_2986 : block 2986 = true := by decide +kernel
private theorem block_2987 : block 2987 = true := by decide +kernel

theorem checked_S331 (b : ℕ) (hl : 2979 ≤ b) (hh : b < 2988) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2979 ∨ b = 2980 ∨ b = 2981 ∨ b = 2982 ∨ b = 2983 ∨ b = 2984 ∨ b = 2985 ∨ b = 2986 ∨ b = 2987 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2979
  · exact block_2980
  · exact block_2981
  · exact block_2982
  · exact block_2983
  · exact block_2984
  · exact block_2985
  · exact block_2986
  · exact block_2987

end BFAsymptotic.ExactNode.CachedNode16
