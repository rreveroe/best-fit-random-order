import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8680 : block 8680 = true := by decide +kernel
private theorem block_8681 : block 8681 = true := by decide +kernel
private theorem block_8682 : block 8682 = true := by decide +kernel
private theorem block_8683 : block 8683 = true := by decide +kernel
private theorem block_8684 : block 8684 = true := by decide +kernel
private theorem block_8685 : block 8685 = true := by decide +kernel
private theorem block_8686 : block 8686 = true := by decide +kernel
private theorem block_8687 : block 8687 = true := by decide +kernel
private theorem block_8688 : block 8688 = true := by decide +kernel
private theorem block_8689 : block 8689 = true := by decide +kernel
private theorem block_8690 : block 8690 = true := by decide +kernel
private theorem block_8691 : block 8691 = true := by decide +kernel
private theorem block_8692 : block 8692 = true := by decide +kernel
private theorem block_8693 : block 8693 = true := by decide +kernel

theorem checked_S620 (b : ℕ) (hl : 8680 ≤ b) (hh : b < 8694) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8680 ∨ b = 8681 ∨ b = 8682 ∨ b = 8683 ∨ b = 8684 ∨ b = 8685 ∨ b = 8686 ∨ b = 8687 ∨ b = 8688 ∨ b = 8689 ∨ b = 8690 ∨ b = 8691 ∨ b = 8692 ∨ b = 8693 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8680
  · exact block_8681
  · exact block_8682
  · exact block_8683
  · exact block_8684
  · exact block_8685
  · exact block_8686
  · exact block_8687
  · exact block_8688
  · exact block_8689
  · exact block_8690
  · exact block_8691
  · exact block_8692
  · exact block_8693

end BFAsymptotic.ExactNode.CachedNode22
