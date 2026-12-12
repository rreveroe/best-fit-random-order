import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2700 : block 2700 = true := by decide +kernel
private theorem block_2701 : block 2701 = true := by decide +kernel
private theorem block_2702 : block 2702 = true := by decide +kernel
private theorem block_2703 : block 2703 = true := by decide +kernel
private theorem block_2704 : block 2704 = true := by decide +kernel
private theorem block_2705 : block 2705 = true := by decide +kernel
private theorem block_2706 : block 2706 = true := by decide +kernel
private theorem block_2707 : block 2707 = true := by decide +kernel
private theorem block_2708 : block 2708 = true := by decide +kernel

theorem checked_S300 (b : ℕ) (hl : 2700 ≤ b) (hh : b < 2709) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2700 ∨ b = 2701 ∨ b = 2702 ∨ b = 2703 ∨ b = 2704 ∨ b = 2705 ∨ b = 2706 ∨ b = 2707 ∨ b = 2708 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2700
  · exact block_2701
  · exact block_2702
  · exact block_2703
  · exact block_2704
  · exact block_2705
  · exact block_2706
  · exact block_2707
  · exact block_2708

end BFAsymptotic.ExactNode.CachedNode16
