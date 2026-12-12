import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2754 : block 2754 = true := by decide +kernel
private theorem block_2755 : block 2755 = true := by decide +kernel
private theorem block_2756 : block 2756 = true := by decide +kernel
private theorem block_2757 : block 2757 = true := by decide +kernel
private theorem block_2758 : block 2758 = true := by decide +kernel
private theorem block_2759 : block 2759 = true := by decide +kernel
private theorem block_2760 : block 2760 = true := by decide +kernel
private theorem block_2761 : block 2761 = true := by decide +kernel
private theorem block_2762 : block 2762 = true := by decide +kernel

theorem checked_S306 (b : ℕ) (hl : 2754 ≤ b) (hh : b < 2763) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2754 ∨ b = 2755 ∨ b = 2756 ∨ b = 2757 ∨ b = 2758 ∨ b = 2759 ∨ b = 2760 ∨ b = 2761 ∨ b = 2762 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2754
  · exact block_2755
  · exact block_2756
  · exact block_2757
  · exact block_2758
  · exact block_2759
  · exact block_2760
  · exact block_2761
  · exact block_2762

end BFAsymptotic.ExactNode.CachedNode16
