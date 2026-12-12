import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2618 : block 2618 = true := by decide +kernel
private theorem block_2619 : block 2619 = true := by decide +kernel
private theorem block_2620 : block 2620 = true := by decide +kernel
private theorem block_2621 : block 2621 = true := by decide +kernel
private theorem block_2622 : block 2622 = true := by decide +kernel
private theorem block_2623 : block 2623 = true := by decide +kernel
private theorem block_2624 : block 2624 = true := by decide +kernel

theorem checked_S374 (b : ℕ) (hl : 2618 ≤ b) (hh : b < 2625) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2618 ∨ b = 2619 ∨ b = 2620 ∨ b = 2621 ∨ b = 2622 ∨ b = 2623 ∨ b = 2624 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2618
  · exact block_2619
  · exact block_2620
  · exact block_2621
  · exact block_2622
  · exact block_2623
  · exact block_2624

end BFAsymptotic.ExactNode.CachedNode15Sorted
