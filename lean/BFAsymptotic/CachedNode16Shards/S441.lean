import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3969 : block 3969 = true := by decide +kernel
private theorem block_3970 : block 3970 = true := by decide +kernel
private theorem block_3971 : block 3971 = true := by decide +kernel
private theorem block_3972 : block 3972 = true := by decide +kernel
private theorem block_3973 : block 3973 = true := by decide +kernel
private theorem block_3974 : block 3974 = true := by decide +kernel
private theorem block_3975 : block 3975 = true := by decide +kernel
private theorem block_3976 : block 3976 = true := by decide +kernel
private theorem block_3977 : block 3977 = true := by decide +kernel

theorem checked_S441 (b : ℕ) (hl : 3969 ≤ b) (hh : b < 3978) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3969 ∨ b = 3970 ∨ b = 3971 ∨ b = 3972 ∨ b = 3973 ∨ b = 3974 ∨ b = 3975 ∨ b = 3976 ∨ b = 3977 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3969
  · exact block_3970
  · exact block_3971
  · exact block_3972
  · exact block_3973
  · exact block_3974
  · exact block_3975
  · exact block_3976
  · exact block_3977

end BFAsymptotic.ExactNode.CachedNode16
