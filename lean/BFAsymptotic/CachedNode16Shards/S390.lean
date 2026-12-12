import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3510 : block 3510 = true := by decide +kernel
private theorem block_3511 : block 3511 = true := by decide +kernel
private theorem block_3512 : block 3512 = true := by decide +kernel
private theorem block_3513 : block 3513 = true := by decide +kernel
private theorem block_3514 : block 3514 = true := by decide +kernel
private theorem block_3515 : block 3515 = true := by decide +kernel
private theorem block_3516 : block 3516 = true := by decide +kernel
private theorem block_3517 : block 3517 = true := by decide +kernel
private theorem block_3518 : block 3518 = true := by decide +kernel

theorem checked_S390 (b : ℕ) (hl : 3510 ≤ b) (hh : b < 3519) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3510 ∨ b = 3511 ∨ b = 3512 ∨ b = 3513 ∨ b = 3514 ∨ b = 3515 ∨ b = 3516 ∨ b = 3517 ∨ b = 3518 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3510
  · exact block_3511
  · exact block_3512
  · exact block_3513
  · exact block_3514
  · exact block_3515
  · exact block_3516
  · exact block_3517
  · exact block_3518

end BFAsymptotic.ExactNode.CachedNode16
