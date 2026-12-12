import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3836 : block 3836 = true := by decide +kernel
private theorem block_3837 : block 3837 = true := by decide +kernel
private theorem block_3838 : block 3838 = true := by decide +kernel
private theorem block_3839 : block 3839 = true := by decide +kernel
private theorem block_3840 : block 3840 = true := by decide +kernel
private theorem block_3841 : block 3841 = true := by decide +kernel
private theorem block_3842 : block 3842 = true := by decide +kernel
private theorem block_3843 : block 3843 = true := by decide +kernel
private theorem block_3844 : block 3844 = true := by decide +kernel
private theorem block_3845 : block 3845 = true := by decide +kernel
private theorem block_3846 : block 3846 = true := by decide +kernel
private theorem block_3847 : block 3847 = true := by decide +kernel
private theorem block_3848 : block 3848 = true := by decide +kernel
private theorem block_3849 : block 3849 = true := by decide +kernel

theorem checked_S274 (b : ℕ) (hl : 3836 ≤ b) (hh : b < 3850) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3836 ∨ b = 3837 ∨ b = 3838 ∨ b = 3839 ∨ b = 3840 ∨ b = 3841 ∨ b = 3842 ∨ b = 3843 ∨ b = 3844 ∨ b = 3845 ∨ b = 3846 ∨ b = 3847 ∨ b = 3848 ∨ b = 3849 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3836
  · exact block_3837
  · exact block_3838
  · exact block_3839
  · exact block_3840
  · exact block_3841
  · exact block_3842
  · exact block_3843
  · exact block_3844
  · exact block_3845
  · exact block_3846
  · exact block_3847
  · exact block_3848
  · exact block_3849

end BFAsymptotic.ExactNode.CachedNode22
