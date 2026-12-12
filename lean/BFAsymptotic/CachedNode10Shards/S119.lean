import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_952 : block 952 = true := by decide +kernel
private theorem block_953 : block 953 = true := by decide +kernel
private theorem block_954 : block 954 = true := by decide +kernel
private theorem block_955 : block 955 = true := by decide +kernel
private theorem block_956 : block 956 = true := by decide +kernel
private theorem block_957 : block 957 = true := by decide +kernel
private theorem block_958 : block 958 = true := by decide +kernel
private theorem block_959 : block 959 = true := by decide +kernel

theorem checked_S119 (b : ℕ) (hl : 952 ≤ b) (hh : b < 960) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 952 ∨ b = 953 ∨ b = 954 ∨ b = 955 ∨ b = 956 ∨ b = 957 ∨ b = 958 ∨ b = 959 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_952
  · exact block_953
  · exact block_954
  · exact block_955
  · exact block_956
  · exact block_957
  · exact block_958
  · exact block_959

end BFAsymptotic.ExactNode.CachedNode10
