import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4774 : block 4774 = true := by decide +kernel
private theorem block_4775 : block 4775 = true := by decide +kernel
private theorem block_4776 : block 4776 = true := by decide +kernel
private theorem block_4777 : block 4777 = true := by decide +kernel
private theorem block_4778 : block 4778 = true := by decide +kernel
private theorem block_4779 : block 4779 = true := by decide +kernel
private theorem block_4780 : block 4780 = true := by decide +kernel
private theorem block_4781 : block 4781 = true := by decide +kernel
private theorem block_4782 : block 4782 = true := by decide +kernel
private theorem block_4783 : block 4783 = true := by decide +kernel
private theorem block_4784 : block 4784 = true := by decide +kernel
private theorem block_4785 : block 4785 = true := by decide +kernel
private theorem block_4786 : block 4786 = true := by decide +kernel
private theorem block_4787 : block 4787 = true := by decide +kernel

theorem checked_S341 (b : ℕ) (hl : 4774 ≤ b) (hh : b < 4788) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4774 ∨ b = 4775 ∨ b = 4776 ∨ b = 4777 ∨ b = 4778 ∨ b = 4779 ∨ b = 4780 ∨ b = 4781 ∨ b = 4782 ∨ b = 4783 ∨ b = 4784 ∨ b = 4785 ∨ b = 4786 ∨ b = 4787 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4774
  · exact block_4775
  · exact block_4776
  · exact block_4777
  · exact block_4778
  · exact block_4779
  · exact block_4780
  · exact block_4781
  · exact block_4782
  · exact block_4783
  · exact block_4784
  · exact block_4785
  · exact block_4786
  · exact block_4787

end BFAsymptotic.ExactNode.CachedNode22
