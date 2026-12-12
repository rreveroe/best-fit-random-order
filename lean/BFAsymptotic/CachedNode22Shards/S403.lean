import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5642 : block 5642 = true := by decide +kernel
private theorem block_5643 : block 5643 = true := by decide +kernel
private theorem block_5644 : block 5644 = true := by decide +kernel
private theorem block_5645 : block 5645 = true := by decide +kernel
private theorem block_5646 : block 5646 = true := by decide +kernel
private theorem block_5647 : block 5647 = true := by decide +kernel
private theorem block_5648 : block 5648 = true := by decide +kernel
private theorem block_5649 : block 5649 = true := by decide +kernel
private theorem block_5650 : block 5650 = true := by decide +kernel
private theorem block_5651 : block 5651 = true := by decide +kernel
private theorem block_5652 : block 5652 = true := by decide +kernel
private theorem block_5653 : block 5653 = true := by decide +kernel
private theorem block_5654 : block 5654 = true := by decide +kernel
private theorem block_5655 : block 5655 = true := by decide +kernel

theorem checked_S403 (b : ℕ) (hl : 5642 ≤ b) (hh : b < 5656) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5642 ∨ b = 5643 ∨ b = 5644 ∨ b = 5645 ∨ b = 5646 ∨ b = 5647 ∨ b = 5648 ∨ b = 5649 ∨ b = 5650 ∨ b = 5651 ∨ b = 5652 ∨ b = 5653 ∨ b = 5654 ∨ b = 5655 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5642
  · exact block_5643
  · exact block_5644
  · exact block_5645
  · exact block_5646
  · exact block_5647
  · exact block_5648
  · exact block_5649
  · exact block_5650
  · exact block_5651
  · exact block_5652
  · exact block_5653
  · exact block_5654
  · exact block_5655

end BFAsymptotic.ExactNode.CachedNode22
