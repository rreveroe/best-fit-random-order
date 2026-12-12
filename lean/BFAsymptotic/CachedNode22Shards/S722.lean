import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10108 : block 10108 = true := by decide +kernel
private theorem block_10109 : block 10109 = true := by decide +kernel
private theorem block_10110 : block 10110 = true := by decide +kernel
private theorem block_10111 : block 10111 = true := by decide +kernel
private theorem block_10112 : block 10112 = true := by decide +kernel
private theorem block_10113 : block 10113 = true := by decide +kernel
private theorem block_10114 : block 10114 = true := by decide +kernel
private theorem block_10115 : block 10115 = true := by decide +kernel
private theorem block_10116 : block 10116 = true := by decide +kernel
private theorem block_10117 : block 10117 = true := by decide +kernel
private theorem block_10118 : block 10118 = true := by decide +kernel
private theorem block_10119 : block 10119 = true := by decide +kernel
private theorem block_10120 : block 10120 = true := by decide +kernel
private theorem block_10121 : block 10121 = true := by decide +kernel

theorem checked_S722 (b : ℕ) (hl : 10108 ≤ b) (hh : b < 10122) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10108 ∨ b = 10109 ∨ b = 10110 ∨ b = 10111 ∨ b = 10112 ∨ b = 10113 ∨ b = 10114 ∨ b = 10115 ∨ b = 10116 ∨ b = 10117 ∨ b = 10118 ∨ b = 10119 ∨ b = 10120 ∨ b = 10121 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10108
  · exact block_10109
  · exact block_10110
  · exact block_10111
  · exact block_10112
  · exact block_10113
  · exact block_10114
  · exact block_10115
  · exact block_10116
  · exact block_10117
  · exact block_10118
  · exact block_10119
  · exact block_10120
  · exact block_10121

end BFAsymptotic.ExactNode.CachedNode22
