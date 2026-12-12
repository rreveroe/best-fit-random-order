import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2610 : block 2610 = true := by decide +kernel
private theorem block_2611 : block 2611 = true := by decide +kernel
private theorem block_2612 : block 2612 = true := by decide +kernel
private theorem block_2613 : block 2613 = true := by decide +kernel
private theorem block_2614 : block 2614 = true := by decide +kernel
private theorem block_2615 : block 2615 = true := by decide +kernel
private theorem block_2616 : block 2616 = true := by decide +kernel
private theorem block_2617 : block 2617 = true := by decide +kernel
private theorem block_2618 : block 2618 = true := by decide +kernel

theorem checked_S290 (b : ℕ) (hl : 2610 ≤ b) (hh : b < 2619) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2610 ∨ b = 2611 ∨ b = 2612 ∨ b = 2613 ∨ b = 2614 ∨ b = 2615 ∨ b = 2616 ∨ b = 2617 ∨ b = 2618 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2610
  · exact block_2611
  · exact block_2612
  · exact block_2613
  · exact block_2614
  · exact block_2615
  · exact block_2616
  · exact block_2617
  · exact block_2618

end BFAsymptotic.ExactNode.CachedNode16
