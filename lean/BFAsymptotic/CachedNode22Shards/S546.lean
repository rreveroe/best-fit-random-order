import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7644 : block 7644 = true := by decide +kernel
private theorem block_7645 : block 7645 = true := by decide +kernel
private theorem block_7646 : block 7646 = true := by decide +kernel
private theorem block_7647 : block 7647 = true := by decide +kernel
private theorem block_7648 : block 7648 = true := by decide +kernel
private theorem block_7649 : block 7649 = true := by decide +kernel
private theorem block_7650 : block 7650 = true := by decide +kernel
private theorem block_7651 : block 7651 = true := by decide +kernel
private theorem block_7652 : block 7652 = true := by decide +kernel
private theorem block_7653 : block 7653 = true := by decide +kernel
private theorem block_7654 : block 7654 = true := by decide +kernel
private theorem block_7655 : block 7655 = true := by decide +kernel
private theorem block_7656 : block 7656 = true := by decide +kernel
private theorem block_7657 : block 7657 = true := by decide +kernel

theorem checked_S546 (b : ℕ) (hl : 7644 ≤ b) (hh : b < 7658) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7644 ∨ b = 7645 ∨ b = 7646 ∨ b = 7647 ∨ b = 7648 ∨ b = 7649 ∨ b = 7650 ∨ b = 7651 ∨ b = 7652 ∨ b = 7653 ∨ b = 7654 ∨ b = 7655 ∨ b = 7656 ∨ b = 7657 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7644
  · exact block_7645
  · exact block_7646
  · exact block_7647
  · exact block_7648
  · exact block_7649
  · exact block_7650
  · exact block_7651
  · exact block_7652
  · exact block_7653
  · exact block_7654
  · exact block_7655
  · exact block_7656
  · exact block_7657

end BFAsymptotic.ExactNode.CachedNode22
