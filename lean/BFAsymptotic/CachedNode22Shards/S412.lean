import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5768 : block 5768 = true := by decide +kernel
private theorem block_5769 : block 5769 = true := by decide +kernel
private theorem block_5770 : block 5770 = true := by decide +kernel
private theorem block_5771 : block 5771 = true := by decide +kernel
private theorem block_5772 : block 5772 = true := by decide +kernel
private theorem block_5773 : block 5773 = true := by decide +kernel
private theorem block_5774 : block 5774 = true := by decide +kernel
private theorem block_5775 : block 5775 = true := by decide +kernel
private theorem block_5776 : block 5776 = true := by decide +kernel
private theorem block_5777 : block 5777 = true := by decide +kernel
private theorem block_5778 : block 5778 = true := by decide +kernel
private theorem block_5779 : block 5779 = true := by decide +kernel
private theorem block_5780 : block 5780 = true := by decide +kernel
private theorem block_5781 : block 5781 = true := by decide +kernel

theorem checked_S412 (b : ℕ) (hl : 5768 ≤ b) (hh : b < 5782) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5768 ∨ b = 5769 ∨ b = 5770 ∨ b = 5771 ∨ b = 5772 ∨ b = 5773 ∨ b = 5774 ∨ b = 5775 ∨ b = 5776 ∨ b = 5777 ∨ b = 5778 ∨ b = 5779 ∨ b = 5780 ∨ b = 5781 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5768
  · exact block_5769
  · exact block_5770
  · exact block_5771
  · exact block_5772
  · exact block_5773
  · exact block_5774
  · exact block_5775
  · exact block_5776
  · exact block_5777
  · exact block_5778
  · exact block_5779
  · exact block_5780
  · exact block_5781

end BFAsymptotic.ExactNode.CachedNode22
