import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4788 : block 4788 = true := by decide +kernel
private theorem block_4789 : block 4789 = true := by decide +kernel
private theorem block_4790 : block 4790 = true := by decide +kernel
private theorem block_4791 : block 4791 = true := by decide +kernel
private theorem block_4792 : block 4792 = true := by decide +kernel
private theorem block_4793 : block 4793 = true := by decide +kernel
private theorem block_4794 : block 4794 = true := by decide +kernel
private theorem block_4795 : block 4795 = true := by decide +kernel
private theorem block_4796 : block 4796 = true := by decide +kernel
private theorem block_4797 : block 4797 = true := by decide +kernel
private theorem block_4798 : block 4798 = true := by decide +kernel
private theorem block_4799 : block 4799 = true := by decide +kernel
private theorem block_4800 : block 4800 = true := by decide +kernel
private theorem block_4801 : block 4801 = true := by decide +kernel

theorem checked_S342 (b : ℕ) (hl : 4788 ≤ b) (hh : b < 4802) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4788 ∨ b = 4789 ∨ b = 4790 ∨ b = 4791 ∨ b = 4792 ∨ b = 4793 ∨ b = 4794 ∨ b = 4795 ∨ b = 4796 ∨ b = 4797 ∨ b = 4798 ∨ b = 4799 ∨ b = 4800 ∨ b = 4801 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4788
  · exact block_4789
  · exact block_4790
  · exact block_4791
  · exact block_4792
  · exact block_4793
  · exact block_4794
  · exact block_4795
  · exact block_4796
  · exact block_4797
  · exact block_4798
  · exact block_4799
  · exact block_4800
  · exact block_4801

end BFAsymptotic.ExactNode.CachedNode22
