import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3535 : block 3535 = true := by decide +kernel
private theorem block_3536 : block 3536 = true := by decide +kernel
private theorem block_3537 : block 3537 = true := by decide +kernel
private theorem block_3538 : block 3538 = true := by decide +kernel
private theorem block_3539 : block 3539 = true := by decide +kernel
private theorem block_3540 : block 3540 = true := by decide +kernel
private theorem block_3541 : block 3541 = true := by decide +kernel

theorem checked_S505 (b : ℕ) (hl : 3535 ≤ b) (hh : b < 3542) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3535 ∨ b = 3536 ∨ b = 3537 ∨ b = 3538 ∨ b = 3539 ∨ b = 3540 ∨ b = 3541 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3535
  · exact block_3536
  · exact block_3537
  · exact block_3538
  · exact block_3539
  · exact block_3540
  · exact block_3541

end BFAsymptotic.ExactNode.CachedNode15Sorted
