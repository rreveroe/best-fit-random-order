import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4732 : block 4732 = true := by decide +kernel
private theorem block_4733 : block 4733 = true := by decide +kernel
private theorem block_4734 : block 4734 = true := by decide +kernel
private theorem block_4735 : block 4735 = true := by decide +kernel
private theorem block_4736 : block 4736 = true := by decide +kernel
private theorem block_4737 : block 4737 = true := by decide +kernel
private theorem block_4738 : block 4738 = true := by decide +kernel
private theorem block_4739 : block 4739 = true := by decide +kernel
private theorem block_4740 : block 4740 = true := by decide +kernel
private theorem block_4741 : block 4741 = true := by decide +kernel
private theorem block_4742 : block 4742 = true := by decide +kernel
private theorem block_4743 : block 4743 = true := by decide +kernel
private theorem block_4744 : block 4744 = true := by decide +kernel
private theorem block_4745 : block 4745 = true := by decide +kernel

theorem checked_S338 (b : ℕ) (hl : 4732 ≤ b) (hh : b < 4746) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4732 ∨ b = 4733 ∨ b = 4734 ∨ b = 4735 ∨ b = 4736 ∨ b = 4737 ∨ b = 4738 ∨ b = 4739 ∨ b = 4740 ∨ b = 4741 ∨ b = 4742 ∨ b = 4743 ∨ b = 4744 ∨ b = 4745 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4732
  · exact block_4733
  · exact block_4734
  · exact block_4735
  · exact block_4736
  · exact block_4737
  · exact block_4738
  · exact block_4739
  · exact block_4740
  · exact block_4741
  · exact block_4742
  · exact block_4743
  · exact block_4744
  · exact block_4745

end BFAsymptotic.ExactNode.CachedNode22
