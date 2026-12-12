import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9814 : block 9814 = true := by decide +kernel
private theorem block_9815 : block 9815 = true := by decide +kernel
private theorem block_9816 : block 9816 = true := by decide +kernel
private theorem block_9817 : block 9817 = true := by decide +kernel
private theorem block_9818 : block 9818 = true := by decide +kernel
private theorem block_9819 : block 9819 = true := by decide +kernel
private theorem block_9820 : block 9820 = true := by decide +kernel
private theorem block_9821 : block 9821 = true := by decide +kernel
private theorem block_9822 : block 9822 = true := by decide +kernel
private theorem block_9823 : block 9823 = true := by decide +kernel
private theorem block_9824 : block 9824 = true := by decide +kernel
private theorem block_9825 : block 9825 = true := by decide +kernel
private theorem block_9826 : block 9826 = true := by decide +kernel
private theorem block_9827 : block 9827 = true := by decide +kernel

theorem checked_S701 (b : ℕ) (hl : 9814 ≤ b) (hh : b < 9828) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9814 ∨ b = 9815 ∨ b = 9816 ∨ b = 9817 ∨ b = 9818 ∨ b = 9819 ∨ b = 9820 ∨ b = 9821 ∨ b = 9822 ∨ b = 9823 ∨ b = 9824 ∨ b = 9825 ∨ b = 9826 ∨ b = 9827 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9814
  · exact block_9815
  · exact block_9816
  · exact block_9817
  · exact block_9818
  · exact block_9819
  · exact block_9820
  · exact block_9821
  · exact block_9822
  · exact block_9823
  · exact block_9824
  · exact block_9825
  · exact block_9826
  · exact block_9827

end BFAsymptotic.ExactNode.CachedNode22
