import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7700 : block 7700 = true := by decide +kernel
private theorem block_7701 : block 7701 = true := by decide +kernel
private theorem block_7702 : block 7702 = true := by decide +kernel
private theorem block_7703 : block 7703 = true := by decide +kernel
private theorem block_7704 : block 7704 = true := by decide +kernel
private theorem block_7705 : block 7705 = true := by decide +kernel
private theorem block_7706 : block 7706 = true := by decide +kernel
private theorem block_7707 : block 7707 = true := by decide +kernel
private theorem block_7708 : block 7708 = true := by decide +kernel
private theorem block_7709 : block 7709 = true := by decide +kernel
private theorem block_7710 : block 7710 = true := by decide +kernel
private theorem block_7711 : block 7711 = true := by decide +kernel
private theorem block_7712 : block 7712 = true := by decide +kernel
private theorem block_7713 : block 7713 = true := by decide +kernel

theorem checked_S550 (b : ℕ) (hl : 7700 ≤ b) (hh : b < 7714) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7700 ∨ b = 7701 ∨ b = 7702 ∨ b = 7703 ∨ b = 7704 ∨ b = 7705 ∨ b = 7706 ∨ b = 7707 ∨ b = 7708 ∨ b = 7709 ∨ b = 7710 ∨ b = 7711 ∨ b = 7712 ∨ b = 7713 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7700
  · exact block_7701
  · exact block_7702
  · exact block_7703
  · exact block_7704
  · exact block_7705
  · exact block_7706
  · exact block_7707
  · exact block_7708
  · exact block_7709
  · exact block_7710
  · exact block_7711
  · exact block_7712
  · exact block_7713

end BFAsymptotic.ExactNode.CachedNode22
