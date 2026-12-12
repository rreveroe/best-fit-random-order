import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7714 : block 7714 = true := by decide +kernel
private theorem block_7715 : block 7715 = true := by decide +kernel
private theorem block_7716 : block 7716 = true := by decide +kernel
private theorem block_7717 : block 7717 = true := by decide +kernel
private theorem block_7718 : block 7718 = true := by decide +kernel
private theorem block_7719 : block 7719 = true := by decide +kernel
private theorem block_7720 : block 7720 = true := by decide +kernel
private theorem block_7721 : block 7721 = true := by decide +kernel
private theorem block_7722 : block 7722 = true := by decide +kernel
private theorem block_7723 : block 7723 = true := by decide +kernel
private theorem block_7724 : block 7724 = true := by decide +kernel
private theorem block_7725 : block 7725 = true := by decide +kernel
private theorem block_7726 : block 7726 = true := by decide +kernel
private theorem block_7727 : block 7727 = true := by decide +kernel

theorem checked_S551 (b : ℕ) (hl : 7714 ≤ b) (hh : b < 7728) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7714 ∨ b = 7715 ∨ b = 7716 ∨ b = 7717 ∨ b = 7718 ∨ b = 7719 ∨ b = 7720 ∨ b = 7721 ∨ b = 7722 ∨ b = 7723 ∨ b = 7724 ∨ b = 7725 ∨ b = 7726 ∨ b = 7727 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7714
  · exact block_7715
  · exact block_7716
  · exact block_7717
  · exact block_7718
  · exact block_7719
  · exact block_7720
  · exact block_7721
  · exact block_7722
  · exact block_7723
  · exact block_7724
  · exact block_7725
  · exact block_7726
  · exact block_7727

end BFAsymptotic.ExactNode.CachedNode22
