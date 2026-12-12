import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8764 : block 8764 = true := by decide +kernel
private theorem block_8765 : block 8765 = true := by decide +kernel
private theorem block_8766 : block 8766 = true := by decide +kernel
private theorem block_8767 : block 8767 = true := by decide +kernel
private theorem block_8768 : block 8768 = true := by decide +kernel
private theorem block_8769 : block 8769 = true := by decide +kernel
private theorem block_8770 : block 8770 = true := by decide +kernel
private theorem block_8771 : block 8771 = true := by decide +kernel
private theorem block_8772 : block 8772 = true := by decide +kernel
private theorem block_8773 : block 8773 = true := by decide +kernel
private theorem block_8774 : block 8774 = true := by decide +kernel
private theorem block_8775 : block 8775 = true := by decide +kernel
private theorem block_8776 : block 8776 = true := by decide +kernel
private theorem block_8777 : block 8777 = true := by decide +kernel

theorem checked_S626 (b : ℕ) (hl : 8764 ≤ b) (hh : b < 8778) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8764 ∨ b = 8765 ∨ b = 8766 ∨ b = 8767 ∨ b = 8768 ∨ b = 8769 ∨ b = 8770 ∨ b = 8771 ∨ b = 8772 ∨ b = 8773 ∨ b = 8774 ∨ b = 8775 ∨ b = 8776 ∨ b = 8777 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8764
  · exact block_8765
  · exact block_8766
  · exact block_8767
  · exact block_8768
  · exact block_8769
  · exact block_8770
  · exact block_8771
  · exact block_8772
  · exact block_8773
  · exact block_8774
  · exact block_8775
  · exact block_8776
  · exact block_8777

end BFAsymptotic.ExactNode.CachedNode22
