import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7728 : block 7728 = true := by decide +kernel
private theorem block_7729 : block 7729 = true := by decide +kernel
private theorem block_7730 : block 7730 = true := by decide +kernel
private theorem block_7731 : block 7731 = true := by decide +kernel
private theorem block_7732 : block 7732 = true := by decide +kernel
private theorem block_7733 : block 7733 = true := by decide +kernel
private theorem block_7734 : block 7734 = true := by decide +kernel
private theorem block_7735 : block 7735 = true := by decide +kernel
private theorem block_7736 : block 7736 = true := by decide +kernel
private theorem block_7737 : block 7737 = true := by decide +kernel
private theorem block_7738 : block 7738 = true := by decide +kernel
private theorem block_7739 : block 7739 = true := by decide +kernel
private theorem block_7740 : block 7740 = true := by decide +kernel
private theorem block_7741 : block 7741 = true := by decide +kernel

theorem checked_S552 (b : ℕ) (hl : 7728 ≤ b) (hh : b < 7742) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7728 ∨ b = 7729 ∨ b = 7730 ∨ b = 7731 ∨ b = 7732 ∨ b = 7733 ∨ b = 7734 ∨ b = 7735 ∨ b = 7736 ∨ b = 7737 ∨ b = 7738 ∨ b = 7739 ∨ b = 7740 ∨ b = 7741 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7728
  · exact block_7729
  · exact block_7730
  · exact block_7731
  · exact block_7732
  · exact block_7733
  · exact block_7734
  · exact block_7735
  · exact block_7736
  · exact block_7737
  · exact block_7738
  · exact block_7739
  · exact block_7740
  · exact block_7741

end BFAsymptotic.ExactNode.CachedNode22
