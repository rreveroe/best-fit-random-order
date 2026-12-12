import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7770 : block 7770 = true := by decide +kernel
private theorem block_7771 : block 7771 = true := by decide +kernel
private theorem block_7772 : block 7772 = true := by decide +kernel
private theorem block_7773 : block 7773 = true := by decide +kernel
private theorem block_7774 : block 7774 = true := by decide +kernel
private theorem block_7775 : block 7775 = true := by decide +kernel
private theorem block_7776 : block 7776 = true := by decide +kernel
private theorem block_7777 : block 7777 = true := by decide +kernel
private theorem block_7778 : block 7778 = true := by decide +kernel
private theorem block_7779 : block 7779 = true := by decide +kernel
private theorem block_7780 : block 7780 = true := by decide +kernel
private theorem block_7781 : block 7781 = true := by decide +kernel
private theorem block_7782 : block 7782 = true := by decide +kernel
private theorem block_7783 : block 7783 = true := by decide +kernel

theorem checked_S555 (b : ℕ) (hl : 7770 ≤ b) (hh : b < 7784) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7770 ∨ b = 7771 ∨ b = 7772 ∨ b = 7773 ∨ b = 7774 ∨ b = 7775 ∨ b = 7776 ∨ b = 7777 ∨ b = 7778 ∨ b = 7779 ∨ b = 7780 ∨ b = 7781 ∨ b = 7782 ∨ b = 7783 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7770
  · exact block_7771
  · exact block_7772
  · exact block_7773
  · exact block_7774
  · exact block_7775
  · exact block_7776
  · exact block_7777
  · exact block_7778
  · exact block_7779
  · exact block_7780
  · exact block_7781
  · exact block_7782
  · exact block_7783

end BFAsymptotic.ExactNode.CachedNode22
