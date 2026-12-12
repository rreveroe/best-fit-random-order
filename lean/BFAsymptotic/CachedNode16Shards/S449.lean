import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4041 : block 4041 = true := by decide +kernel
private theorem block_4042 : block 4042 = true := by decide +kernel
private theorem block_4043 : block 4043 = true := by decide +kernel
private theorem block_4044 : block 4044 = true := by decide +kernel
private theorem block_4045 : block 4045 = true := by decide +kernel
private theorem block_4046 : block 4046 = true := by decide +kernel
private theorem block_4047 : block 4047 = true := by decide +kernel
private theorem block_4048 : block 4048 = true := by decide +kernel
private theorem block_4049 : block 4049 = true := by decide +kernel

theorem checked_S449 (b : ℕ) (hl : 4041 ≤ b) (hh : b < 4050) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4041 ∨ b = 4042 ∨ b = 4043 ∨ b = 4044 ∨ b = 4045 ∨ b = 4046 ∨ b = 4047 ∨ b = 4048 ∨ b = 4049 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4041
  · exact block_4042
  · exact block_4043
  · exact block_4044
  · exact block_4045
  · exact block_4046
  · exact block_4047
  · exact block_4048
  · exact block_4049

end BFAsymptotic.ExactNode.CachedNode16
