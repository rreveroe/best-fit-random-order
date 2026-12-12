import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_2625 : block 2625 = true := by decide +kernel
private theorem block_2626 : block 2626 = true := by decide +kernel
private theorem block_2627 : block 2627 = true := by decide +kernel
private theorem block_2628 : block 2628 = true := by decide +kernel
private theorem block_2629 : block 2629 = true := by decide +kernel
private theorem block_2630 : block 2630 = true := by decide +kernel
private theorem block_2631 : block 2631 = true := by decide +kernel

theorem checked_S187 (b : ℕ) (hl : 2618 ≤ b) (hh : b < 2632) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2618 ∨ b = 2619 ∨ b = 2620 ∨ b = 2621 ∨ b = 2622 ∨ b = 2623 ∨ b = 2624 ∨ b = 2625 ∨ b = 2626 ∨ b = 2627 ∨ b = 2628 ∨ b = 2629 ∨ b = 2630 ∨ b = 2631 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2618
  · exact block_2619
  · exact block_2620
  · exact block_2621
  · exact block_2622
  · exact block_2623
  · exact block_2624
  · exact block_2625
  · exact block_2626
  · exact block_2627
  · exact block_2628
  · exact block_2629
  · exact block_2630
  · exact block_2631

end BFAsymptotic.ExactNode.CachedNode22
