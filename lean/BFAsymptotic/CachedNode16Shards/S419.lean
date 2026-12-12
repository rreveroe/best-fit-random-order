import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3771 : block 3771 = true := by decide +kernel
private theorem block_3772 : block 3772 = true := by decide +kernel
private theorem block_3773 : block 3773 = true := by decide +kernel
private theorem block_3774 : block 3774 = true := by decide +kernel
private theorem block_3775 : block 3775 = true := by decide +kernel
private theorem block_3776 : block 3776 = true := by decide +kernel
private theorem block_3777 : block 3777 = true := by decide +kernel
private theorem block_3778 : block 3778 = true := by decide +kernel
private theorem block_3779 : block 3779 = true := by decide +kernel

theorem checked_S419 (b : ℕ) (hl : 3771 ≤ b) (hh : b < 3780) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3771 ∨ b = 3772 ∨ b = 3773 ∨ b = 3774 ∨ b = 3775 ∨ b = 3776 ∨ b = 3777 ∨ b = 3778 ∨ b = 3779 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3771
  · exact block_3772
  · exact block_3773
  · exact block_3774
  · exact block_3775
  · exact block_3776
  · exact block_3777
  · exact block_3778
  · exact block_3779

end BFAsymptotic.ExactNode.CachedNode16
