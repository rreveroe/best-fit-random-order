import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_920 : block 920 = true := by decide +kernel
private theorem block_921 : block 921 = true := by decide +kernel
private theorem block_922 : block 922 = true := by decide +kernel
private theorem block_923 : block 923 = true := by decide +kernel
private theorem block_924 : block 924 = true := by decide +kernel
private theorem block_925 : block 925 = true := by decide +kernel
private theorem block_926 : block 926 = true := by decide +kernel
private theorem block_927 : block 927 = true := by decide +kernel
private theorem block_928 : block 928 = true := by decide +kernel
private theorem block_929 : block 929 = true := by decide +kernel

theorem checked_S092 (b : ℕ) (hl : 920 ≤ b) (hh : b < 930) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 920 ∨ b = 921 ∨ b = 922 ∨ b = 923 ∨ b = 924 ∨ b = 925 ∨ b = 926 ∨ b = 927 ∨ b = 928 ∨ b = 929 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_920
  · exact block_921
  · exact block_922
  · exact block_923
  · exact block_924
  · exact block_925
  · exact block_926
  · exact block_927
  · exact block_928
  · exact block_929

end BFAsymptotic.ExactNode.CachedNode11
