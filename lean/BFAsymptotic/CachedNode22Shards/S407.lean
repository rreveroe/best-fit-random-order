import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5698 : block 5698 = true := by decide +kernel
private theorem block_5699 : block 5699 = true := by decide +kernel
private theorem block_5700 : block 5700 = true := by decide +kernel
private theorem block_5701 : block 5701 = true := by decide +kernel
private theorem block_5702 : block 5702 = true := by decide +kernel
private theorem block_5703 : block 5703 = true := by decide +kernel
private theorem block_5704 : block 5704 = true := by decide +kernel
private theorem block_5705 : block 5705 = true := by decide +kernel
private theorem block_5706 : block 5706 = true := by decide +kernel
private theorem block_5707 : block 5707 = true := by decide +kernel
private theorem block_5708 : block 5708 = true := by decide +kernel
private theorem block_5709 : block 5709 = true := by decide +kernel
private theorem block_5710 : block 5710 = true := by decide +kernel
private theorem block_5711 : block 5711 = true := by decide +kernel

theorem checked_S407 (b : ℕ) (hl : 5698 ≤ b) (hh : b < 5712) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5698 ∨ b = 5699 ∨ b = 5700 ∨ b = 5701 ∨ b = 5702 ∨ b = 5703 ∨ b = 5704 ∨ b = 5705 ∨ b = 5706 ∨ b = 5707 ∨ b = 5708 ∨ b = 5709 ∨ b = 5710 ∨ b = 5711 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5698
  · exact block_5699
  · exact block_5700
  · exact block_5701
  · exact block_5702
  · exact block_5703
  · exact block_5704
  · exact block_5705
  · exact block_5706
  · exact block_5707
  · exact block_5708
  · exact block_5709
  · exact block_5710
  · exact block_5711

end BFAsymptotic.ExactNode.CachedNode22
