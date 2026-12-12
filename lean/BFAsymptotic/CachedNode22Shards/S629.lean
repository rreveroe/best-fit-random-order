import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8806 : block 8806 = true := by decide +kernel
private theorem block_8807 : block 8807 = true := by decide +kernel
private theorem block_8808 : block 8808 = true := by decide +kernel
private theorem block_8809 : block 8809 = true := by decide +kernel
private theorem block_8810 : block 8810 = true := by decide +kernel
private theorem block_8811 : block 8811 = true := by decide +kernel
private theorem block_8812 : block 8812 = true := by decide +kernel
private theorem block_8813 : block 8813 = true := by decide +kernel
private theorem block_8814 : block 8814 = true := by decide +kernel
private theorem block_8815 : block 8815 = true := by decide +kernel
private theorem block_8816 : block 8816 = true := by decide +kernel
private theorem block_8817 : block 8817 = true := by decide +kernel
private theorem block_8818 : block 8818 = true := by decide +kernel
private theorem block_8819 : block 8819 = true := by decide +kernel

theorem checked_S629 (b : ℕ) (hl : 8806 ≤ b) (hh : b < 8820) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8806 ∨ b = 8807 ∨ b = 8808 ∨ b = 8809 ∨ b = 8810 ∨ b = 8811 ∨ b = 8812 ∨ b = 8813 ∨ b = 8814 ∨ b = 8815 ∨ b = 8816 ∨ b = 8817 ∨ b = 8818 ∨ b = 8819 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8806
  · exact block_8807
  · exact block_8808
  · exact block_8809
  · exact block_8810
  · exact block_8811
  · exact block_8812
  · exact block_8813
  · exact block_8814
  · exact block_8815
  · exact block_8816
  · exact block_8817
  · exact block_8818
  · exact block_8819

end BFAsymptotic.ExactNode.CachedNode22
