import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8708 : block 8708 = true := by decide +kernel
private theorem block_8709 : block 8709 = true := by decide +kernel
private theorem block_8710 : block 8710 = true := by decide +kernel
private theorem block_8711 : block 8711 = true := by decide +kernel
private theorem block_8712 : block 8712 = true := by decide +kernel
private theorem block_8713 : block 8713 = true := by decide +kernel
private theorem block_8714 : block 8714 = true := by decide +kernel
private theorem block_8715 : block 8715 = true := by decide +kernel
private theorem block_8716 : block 8716 = true := by decide +kernel
private theorem block_8717 : block 8717 = true := by decide +kernel
private theorem block_8718 : block 8718 = true := by decide +kernel
private theorem block_8719 : block 8719 = true := by decide +kernel
private theorem block_8720 : block 8720 = true := by decide +kernel
private theorem block_8721 : block 8721 = true := by decide +kernel

theorem checked_S622 (b : ℕ) (hl : 8708 ≤ b) (hh : b < 8722) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8708 ∨ b = 8709 ∨ b = 8710 ∨ b = 8711 ∨ b = 8712 ∨ b = 8713 ∨ b = 8714 ∨ b = 8715 ∨ b = 8716 ∨ b = 8717 ∨ b = 8718 ∨ b = 8719 ∨ b = 8720 ∨ b = 8721 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8708
  · exact block_8709
  · exact block_8710
  · exact block_8711
  · exact block_8712
  · exact block_8713
  · exact block_8714
  · exact block_8715
  · exact block_8716
  · exact block_8717
  · exact block_8718
  · exact block_8719
  · exact block_8720
  · exact block_8721

end BFAsymptotic.ExactNode.CachedNode22
