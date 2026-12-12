import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7756 : block 7756 = true := by decide +kernel
private theorem block_7757 : block 7757 = true := by decide +kernel
private theorem block_7758 : block 7758 = true := by decide +kernel
private theorem block_7759 : block 7759 = true := by decide +kernel
private theorem block_7760 : block 7760 = true := by decide +kernel
private theorem block_7761 : block 7761 = true := by decide +kernel
private theorem block_7762 : block 7762 = true := by decide +kernel
private theorem block_7763 : block 7763 = true := by decide +kernel
private theorem block_7764 : block 7764 = true := by decide +kernel
private theorem block_7765 : block 7765 = true := by decide +kernel
private theorem block_7766 : block 7766 = true := by decide +kernel
private theorem block_7767 : block 7767 = true := by decide +kernel
private theorem block_7768 : block 7768 = true := by decide +kernel
private theorem block_7769 : block 7769 = true := by decide +kernel

theorem checked_S554 (b : ℕ) (hl : 7756 ≤ b) (hh : b < 7770) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7756 ∨ b = 7757 ∨ b = 7758 ∨ b = 7759 ∨ b = 7760 ∨ b = 7761 ∨ b = 7762 ∨ b = 7763 ∨ b = 7764 ∨ b = 7765 ∨ b = 7766 ∨ b = 7767 ∨ b = 7768 ∨ b = 7769 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7756
  · exact block_7757
  · exact block_7758
  · exact block_7759
  · exact block_7760
  · exact block_7761
  · exact block_7762
  · exact block_7763
  · exact block_7764
  · exact block_7765
  · exact block_7766
  · exact block_7767
  · exact block_7768
  · exact block_7769

end BFAsymptotic.ExactNode.CachedNode22
