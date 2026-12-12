import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3724 : block 3724 = true := by decide +kernel
private theorem block_3725 : block 3725 = true := by decide +kernel
private theorem block_3726 : block 3726 = true := by decide +kernel
private theorem block_3727 : block 3727 = true := by decide +kernel
private theorem block_3728 : block 3728 = true := by decide +kernel
private theorem block_3729 : block 3729 = true := by decide +kernel
private theorem block_3730 : block 3730 = true := by decide +kernel
private theorem block_3731 : block 3731 = true := by decide +kernel
private theorem block_3732 : block 3732 = true := by decide +kernel
private theorem block_3733 : block 3733 = true := by decide +kernel
private theorem block_3734 : block 3734 = true := by decide +kernel
private theorem block_3735 : block 3735 = true := by decide +kernel
private theorem block_3736 : block 3736 = true := by decide +kernel
private theorem block_3737 : block 3737 = true := by decide +kernel

theorem checked_S266 (b : ℕ) (hl : 3724 ≤ b) (hh : b < 3738) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3724 ∨ b = 3725 ∨ b = 3726 ∨ b = 3727 ∨ b = 3728 ∨ b = 3729 ∨ b = 3730 ∨ b = 3731 ∨ b = 3732 ∨ b = 3733 ∨ b = 3734 ∨ b = 3735 ∨ b = 3736 ∨ b = 3737 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3724
  · exact block_3725
  · exact block_3726
  · exact block_3727
  · exact block_3728
  · exact block_3729
  · exact block_3730
  · exact block_3731
  · exact block_3732
  · exact block_3733
  · exact block_3734
  · exact block_3735
  · exact block_3736
  · exact block_3737

end BFAsymptotic.ExactNode.CachedNode22
