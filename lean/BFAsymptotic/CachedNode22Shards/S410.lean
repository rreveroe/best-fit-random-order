import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5740 : block 5740 = true := by decide +kernel
private theorem block_5741 : block 5741 = true := by decide +kernel
private theorem block_5742 : block 5742 = true := by decide +kernel
private theorem block_5743 : block 5743 = true := by decide +kernel
private theorem block_5744 : block 5744 = true := by decide +kernel
private theorem block_5745 : block 5745 = true := by decide +kernel
private theorem block_5746 : block 5746 = true := by decide +kernel
private theorem block_5747 : block 5747 = true := by decide +kernel
private theorem block_5748 : block 5748 = true := by decide +kernel
private theorem block_5749 : block 5749 = true := by decide +kernel
private theorem block_5750 : block 5750 = true := by decide +kernel
private theorem block_5751 : block 5751 = true := by decide +kernel
private theorem block_5752 : block 5752 = true := by decide +kernel
private theorem block_5753 : block 5753 = true := by decide +kernel

theorem checked_S410 (b : ℕ) (hl : 5740 ≤ b) (hh : b < 5754) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5740 ∨ b = 5741 ∨ b = 5742 ∨ b = 5743 ∨ b = 5744 ∨ b = 5745 ∨ b = 5746 ∨ b = 5747 ∨ b = 5748 ∨ b = 5749 ∨ b = 5750 ∨ b = 5751 ∨ b = 5752 ∨ b = 5753 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5740
  · exact block_5741
  · exact block_5742
  · exact block_5743
  · exact block_5744
  · exact block_5745
  · exact block_5746
  · exact block_5747
  · exact block_5748
  · exact block_5749
  · exact block_5750
  · exact block_5751
  · exact block_5752
  · exact block_5753

end BFAsymptotic.ExactNode.CachedNode22
