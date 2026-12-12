import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3960 : block 3960 = true := by decide +kernel
private theorem block_3961 : block 3961 = true := by decide +kernel
private theorem block_3962 : block 3962 = true := by decide +kernel
private theorem block_3963 : block 3963 = true := by decide +kernel
private theorem block_3964 : block 3964 = true := by decide +kernel
private theorem block_3965 : block 3965 = true := by decide +kernel
private theorem block_3966 : block 3966 = true := by decide +kernel
private theorem block_3967 : block 3967 = true := by decide +kernel
private theorem block_3968 : block 3968 = true := by decide +kernel

theorem checked_S440 (b : ℕ) (hl : 3960 ≤ b) (hh : b < 3969) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3960 ∨ b = 3961 ∨ b = 3962 ∨ b = 3963 ∨ b = 3964 ∨ b = 3965 ∨ b = 3966 ∨ b = 3967 ∨ b = 3968 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3960
  · exact block_3961
  · exact block_3962
  · exact block_3963
  · exact block_3964
  · exact block_3965
  · exact block_3966
  · exact block_3967
  · exact block_3968

end BFAsymptotic.ExactNode.CachedNode16
