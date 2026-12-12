import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3897 : block 3897 = true := by decide +kernel
private theorem block_3898 : block 3898 = true := by decide +kernel
private theorem block_3899 : block 3899 = true := by decide +kernel
private theorem block_3900 : block 3900 = true := by decide +kernel
private theorem block_3901 : block 3901 = true := by decide +kernel
private theorem block_3902 : block 3902 = true := by decide +kernel
private theorem block_3903 : block 3903 = true := by decide +kernel
private theorem block_3904 : block 3904 = true := by decide +kernel
private theorem block_3905 : block 3905 = true := by decide +kernel

theorem checked_S433 (b : ℕ) (hl : 3897 ≤ b) (hh : b < 3906) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3897 ∨ b = 3898 ∨ b = 3899 ∨ b = 3900 ∨ b = 3901 ∨ b = 3902 ∨ b = 3903 ∨ b = 3904 ∨ b = 3905 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3897
  · exact block_3898
  · exact block_3899
  · exact block_3900
  · exact block_3901
  · exact block_3902
  · exact block_3903
  · exact block_3904
  · exact block_3905

end BFAsymptotic.ExactNode.CachedNode16
