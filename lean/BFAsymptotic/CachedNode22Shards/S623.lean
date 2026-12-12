import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8722 : block 8722 = true := by decide +kernel
private theorem block_8723 : block 8723 = true := by decide +kernel
private theorem block_8724 : block 8724 = true := by decide +kernel
private theorem block_8725 : block 8725 = true := by decide +kernel
private theorem block_8726 : block 8726 = true := by decide +kernel
private theorem block_8727 : block 8727 = true := by decide +kernel
private theorem block_8728 : block 8728 = true := by decide +kernel
private theorem block_8729 : block 8729 = true := by decide +kernel
private theorem block_8730 : block 8730 = true := by decide +kernel
private theorem block_8731 : block 8731 = true := by decide +kernel
private theorem block_8732 : block 8732 = true := by decide +kernel
private theorem block_8733 : block 8733 = true := by decide +kernel
private theorem block_8734 : block 8734 = true := by decide +kernel
private theorem block_8735 : block 8735 = true := by decide +kernel

theorem checked_S623 (b : ℕ) (hl : 8722 ≤ b) (hh : b < 8736) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8722 ∨ b = 8723 ∨ b = 8724 ∨ b = 8725 ∨ b = 8726 ∨ b = 8727 ∨ b = 8728 ∨ b = 8729 ∨ b = 8730 ∨ b = 8731 ∨ b = 8732 ∨ b = 8733 ∨ b = 8734 ∨ b = 8735 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8722
  · exact block_8723
  · exact block_8724
  · exact block_8725
  · exact block_8726
  · exact block_8727
  · exact block_8728
  · exact block_8729
  · exact block_8730
  · exact block_8731
  · exact block_8732
  · exact block_8733
  · exact block_8734
  · exact block_8735

end BFAsymptotic.ExactNode.CachedNode22
