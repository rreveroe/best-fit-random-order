import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10710 : block 10710 = true := by decide +kernel
private theorem block_10711 : block 10711 = true := by decide +kernel
private theorem block_10712 : block 10712 = true := by decide +kernel
private theorem block_10713 : block 10713 = true := by decide +kernel
private theorem block_10714 : block 10714 = true := by decide +kernel
private theorem block_10715 : block 10715 = true := by decide +kernel
private theorem block_10716 : block 10716 = true := by decide +kernel
private theorem block_10717 : block 10717 = true := by decide +kernel
private theorem block_10718 : block 10718 = true := by decide +kernel
private theorem block_10719 : block 10719 = true := by decide +kernel
private theorem block_10720 : block 10720 = true := by decide +kernel
private theorem block_10721 : block 10721 = true := by decide +kernel
private theorem block_10722 : block 10722 = true := by decide +kernel
private theorem block_10723 : block 10723 = true := by decide +kernel

theorem checked_S765 (b : ℕ) (hl : 10710 ≤ b) (hh : b < 10724) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10710 ∨ b = 10711 ∨ b = 10712 ∨ b = 10713 ∨ b = 10714 ∨ b = 10715 ∨ b = 10716 ∨ b = 10717 ∨ b = 10718 ∨ b = 10719 ∨ b = 10720 ∨ b = 10721 ∨ b = 10722 ∨ b = 10723 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10710
  · exact block_10711
  · exact block_10712
  · exact block_10713
  · exact block_10714
  · exact block_10715
  · exact block_10716
  · exact block_10717
  · exact block_10718
  · exact block_10719
  · exact block_10720
  · exact block_10721
  · exact block_10722
  · exact block_10723

end BFAsymptotic.ExactNode.CachedNode22
