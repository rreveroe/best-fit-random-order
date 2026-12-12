import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3762 : block 3762 = true := by decide +kernel
private theorem block_3763 : block 3763 = true := by decide +kernel
private theorem block_3764 : block 3764 = true := by decide +kernel
private theorem block_3765 : block 3765 = true := by decide +kernel
private theorem block_3766 : block 3766 = true := by decide +kernel
private theorem block_3767 : block 3767 = true := by decide +kernel
private theorem block_3768 : block 3768 = true := by decide +kernel
private theorem block_3769 : block 3769 = true := by decide +kernel
private theorem block_3770 : block 3770 = true := by decide +kernel

theorem checked_S418 (b : ℕ) (hl : 3762 ≤ b) (hh : b < 3771) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3762 ∨ b = 3763 ∨ b = 3764 ∨ b = 3765 ∨ b = 3766 ∨ b = 3767 ∨ b = 3768 ∨ b = 3769 ∨ b = 3770 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3762
  · exact block_3763
  · exact block_3764
  · exact block_3765
  · exact block_3766
  · exact block_3767
  · exact block_3768
  · exact block_3769
  · exact block_3770

end BFAsymptotic.ExactNode.CachedNode16
