import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2702 : block 2702 = true := by decide +kernel
private theorem block_2703 : block 2703 = true := by decide +kernel
private theorem block_2704 : block 2704 = true := by decide +kernel
private theorem block_2705 : block 2705 = true := by decide +kernel
private theorem block_2706 : block 2706 = true := by decide +kernel
private theorem block_2707 : block 2707 = true := by decide +kernel
private theorem block_2708 : block 2708 = true := by decide +kernel
private theorem block_2709 : block 2709 = true := by decide +kernel
private theorem block_2710 : block 2710 = true := by decide +kernel
private theorem block_2711 : block 2711 = true := by decide +kernel
private theorem block_2712 : block 2712 = true := by decide +kernel
private theorem block_2713 : block 2713 = true := by decide +kernel
private theorem block_2714 : block 2714 = true := by decide +kernel
private theorem block_2715 : block 2715 = true := by decide +kernel

theorem checked_S193 (b : ℕ) (hl : 2702 ≤ b) (hh : b < 2716) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2702 ∨ b = 2703 ∨ b = 2704 ∨ b = 2705 ∨ b = 2706 ∨ b = 2707 ∨ b = 2708 ∨ b = 2709 ∨ b = 2710 ∨ b = 2711 ∨ b = 2712 ∨ b = 2713 ∨ b = 2714 ∨ b = 2715 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2702
  · exact block_2703
  · exact block_2704
  · exact block_2705
  · exact block_2706
  · exact block_2707
  · exact block_2708
  · exact block_2709
  · exact block_2710
  · exact block_2711
  · exact block_2712
  · exact block_2713
  · exact block_2714
  · exact block_2715

end BFAsymptotic.ExactNode.CachedNode22
