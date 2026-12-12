import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6790 : block 6790 = true := by decide +kernel
private theorem block_6791 : block 6791 = true := by decide +kernel
private theorem block_6792 : block 6792 = true := by decide +kernel
private theorem block_6793 : block 6793 = true := by decide +kernel
private theorem block_6794 : block 6794 = true := by decide +kernel
private theorem block_6795 : block 6795 = true := by decide +kernel
private theorem block_6796 : block 6796 = true := by decide +kernel
private theorem block_6797 : block 6797 = true := by decide +kernel
private theorem block_6798 : block 6798 = true := by decide +kernel
private theorem block_6799 : block 6799 = true := by decide +kernel
private theorem block_6800 : block 6800 = true := by decide +kernel
private theorem block_6801 : block 6801 = true := by decide +kernel
private theorem block_6802 : block 6802 = true := by decide +kernel
private theorem block_6803 : block 6803 = true := by decide +kernel

theorem checked_S485 (b : ℕ) (hl : 6790 ≤ b) (hh : b < 6804) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6790 ∨ b = 6791 ∨ b = 6792 ∨ b = 6793 ∨ b = 6794 ∨ b = 6795 ∨ b = 6796 ∨ b = 6797 ∨ b = 6798 ∨ b = 6799 ∨ b = 6800 ∨ b = 6801 ∨ b = 6802 ∨ b = 6803 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6790
  · exact block_6791
  · exact block_6792
  · exact block_6793
  · exact block_6794
  · exact block_6795
  · exact block_6796
  · exact block_6797
  · exact block_6798
  · exact block_6799
  · exact block_6800
  · exact block_6801
  · exact block_6802
  · exact block_6803

end BFAsymptotic.ExactNode.CachedNode22
