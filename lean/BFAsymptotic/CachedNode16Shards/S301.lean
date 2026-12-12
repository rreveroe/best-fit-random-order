import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2709 : block 2709 = true := by decide +kernel
private theorem block_2710 : block 2710 = true := by decide +kernel
private theorem block_2711 : block 2711 = true := by decide +kernel
private theorem block_2712 : block 2712 = true := by decide +kernel
private theorem block_2713 : block 2713 = true := by decide +kernel
private theorem block_2714 : block 2714 = true := by decide +kernel
private theorem block_2715 : block 2715 = true := by decide +kernel
private theorem block_2716 : block 2716 = true := by decide +kernel
private theorem block_2717 : block 2717 = true := by decide +kernel

theorem checked_S301 (b : ℕ) (hl : 2709 ≤ b) (hh : b < 2718) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2709 ∨ b = 2710 ∨ b = 2711 ∨ b = 2712 ∨ b = 2713 ∨ b = 2714 ∨ b = 2715 ∨ b = 2716 ∨ b = 2717 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2709
  · exact block_2710
  · exact block_2711
  · exact block_2712
  · exact block_2713
  · exact block_2714
  · exact block_2715
  · exact block_2716
  · exact block_2717

end BFAsymptotic.ExactNode.CachedNode16
