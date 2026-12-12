import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_790 : block 790 = true := by decide +kernel
private theorem block_791 : block 791 = true := by decide +kernel
private theorem block_792 : block 792 = true := by decide +kernel
private theorem block_793 : block 793 = true := by decide +kernel
private theorem block_794 : block 794 = true := by decide +kernel
private theorem block_795 : block 795 = true := by decide +kernel
private theorem block_796 : block 796 = true := by decide +kernel
private theorem block_797 : block 797 = true := by decide +kernel
private theorem block_798 : block 798 = true := by decide +kernel
private theorem block_799 : block 799 = true := by decide +kernel

theorem checked_S079 (b : ℕ) (hl : 790 ≤ b) (hh : b < 800) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 790 ∨ b = 791 ∨ b = 792 ∨ b = 793 ∨ b = 794 ∨ b = 795 ∨ b = 796 ∨ b = 797 ∨ b = 798 ∨ b = 799 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_790
  · exact block_791
  · exact block_792
  · exact block_793
  · exact block_794
  · exact block_795
  · exact block_796
  · exact block_797
  · exact block_798
  · exact block_799

end BFAsymptotic.ExactNode.CachedNode12
