import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3962 : block 3962 = true := by decide +kernel
private theorem block_3963 : block 3963 = true := by decide +kernel
private theorem block_3964 : block 3964 = true := by decide +kernel
private theorem block_3965 : block 3965 = true := by decide +kernel
private theorem block_3966 : block 3966 = true := by decide +kernel
private theorem block_3967 : block 3967 = true := by decide +kernel
private theorem block_3968 : block 3968 = true := by decide +kernel
private theorem block_3969 : block 3969 = true := by decide +kernel
private theorem block_3970 : block 3970 = true := by decide +kernel
private theorem block_3971 : block 3971 = true := by decide +kernel
private theorem block_3972 : block 3972 = true := by decide +kernel
private theorem block_3973 : block 3973 = true := by decide +kernel
private theorem block_3974 : block 3974 = true := by decide +kernel
private theorem block_3975 : block 3975 = true := by decide +kernel

theorem checked_S283 (b : ℕ) (hl : 3962 ≤ b) (hh : b < 3976) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3962 ∨ b = 3963 ∨ b = 3964 ∨ b = 3965 ∨ b = 3966 ∨ b = 3967 ∨ b = 3968 ∨ b = 3969 ∨ b = 3970 ∨ b = 3971 ∨ b = 3972 ∨ b = 3973 ∨ b = 3974 ∨ b = 3975 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3962
  · exact block_3963
  · exact block_3964
  · exact block_3965
  · exact block_3966
  · exact block_3967
  · exact block_3968
  · exact block_3969
  · exact block_3970
  · exact block_3971
  · exact block_3972
  · exact block_3973
  · exact block_3974
  · exact block_3975

end BFAsymptotic.ExactNode.CachedNode22
