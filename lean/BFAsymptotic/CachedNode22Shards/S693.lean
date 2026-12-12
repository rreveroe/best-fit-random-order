import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9702 : block 9702 = true := by decide +kernel
private theorem block_9703 : block 9703 = true := by decide +kernel
private theorem block_9704 : block 9704 = true := by decide +kernel
private theorem block_9705 : block 9705 = true := by decide +kernel
private theorem block_9706 : block 9706 = true := by decide +kernel
private theorem block_9707 : block 9707 = true := by decide +kernel
private theorem block_9708 : block 9708 = true := by decide +kernel
private theorem block_9709 : block 9709 = true := by decide +kernel
private theorem block_9710 : block 9710 = true := by decide +kernel
private theorem block_9711 : block 9711 = true := by decide +kernel
private theorem block_9712 : block 9712 = true := by decide +kernel
private theorem block_9713 : block 9713 = true := by decide +kernel
private theorem block_9714 : block 9714 = true := by decide +kernel
private theorem block_9715 : block 9715 = true := by decide +kernel

theorem checked_S693 (b : ℕ) (hl : 9702 ≤ b) (hh : b < 9716) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9702 ∨ b = 9703 ∨ b = 9704 ∨ b = 9705 ∨ b = 9706 ∨ b = 9707 ∨ b = 9708 ∨ b = 9709 ∨ b = 9710 ∨ b = 9711 ∨ b = 9712 ∨ b = 9713 ∨ b = 9714 ∨ b = 9715 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9702
  · exact block_9703
  · exact block_9704
  · exact block_9705
  · exact block_9706
  · exact block_9707
  · exact block_9708
  · exact block_9709
  · exact block_9710
  · exact block_9711
  · exact block_9712
  · exact block_9713
  · exact block_9714
  · exact block_9715

end BFAsymptotic.ExactNode.CachedNode22
