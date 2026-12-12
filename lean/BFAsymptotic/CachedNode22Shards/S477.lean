import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6678 : block 6678 = true := by decide +kernel
private theorem block_6679 : block 6679 = true := by decide +kernel
private theorem block_6680 : block 6680 = true := by decide +kernel
private theorem block_6681 : block 6681 = true := by decide +kernel
private theorem block_6682 : block 6682 = true := by decide +kernel
private theorem block_6683 : block 6683 = true := by decide +kernel
private theorem block_6684 : block 6684 = true := by decide +kernel
private theorem block_6685 : block 6685 = true := by decide +kernel
private theorem block_6686 : block 6686 = true := by decide +kernel
private theorem block_6687 : block 6687 = true := by decide +kernel
private theorem block_6688 : block 6688 = true := by decide +kernel
private theorem block_6689 : block 6689 = true := by decide +kernel
private theorem block_6690 : block 6690 = true := by decide +kernel
private theorem block_6691 : block 6691 = true := by decide +kernel

theorem checked_S477 (b : ℕ) (hl : 6678 ≤ b) (hh : b < 6692) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6678 ∨ b = 6679 ∨ b = 6680 ∨ b = 6681 ∨ b = 6682 ∨ b = 6683 ∨ b = 6684 ∨ b = 6685 ∨ b = 6686 ∨ b = 6687 ∨ b = 6688 ∨ b = 6689 ∨ b = 6690 ∨ b = 6691 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6678
  · exact block_6679
  · exact block_6680
  · exact block_6681
  · exact block_6682
  · exact block_6683
  · exact block_6684
  · exact block_6685
  · exact block_6686
  · exact block_6687
  · exact block_6688
  · exact block_6689
  · exact block_6690
  · exact block_6691

end BFAsymptotic.ExactNode.CachedNode22
