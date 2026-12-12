import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11102 : block 11102 = true := by decide +kernel
private theorem block_11103 : block 11103 = true := by decide +kernel
private theorem block_11104 : block 11104 = true := by decide +kernel
private theorem block_11105 : block 11105 = true := by decide +kernel
private theorem block_11106 : block 11106 = true := by decide +kernel
private theorem block_11107 : block 11107 = true := by decide +kernel
private theorem block_11108 : block 11108 = true := by decide +kernel
private theorem block_11109 : block 11109 = true := by decide +kernel
private theorem block_11110 : block 11110 = true := by decide +kernel
private theorem block_11111 : block 11111 = true := by decide +kernel
private theorem block_11112 : block 11112 = true := by decide +kernel
private theorem block_11113 : block 11113 = true := by decide +kernel
private theorem block_11114 : block 11114 = true := by decide +kernel
private theorem block_11115 : block 11115 = true := by decide +kernel

theorem checked_S793 (b : ℕ) (hl : 11102 ≤ b) (hh : b < 11116) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11102 ∨ b = 11103 ∨ b = 11104 ∨ b = 11105 ∨ b = 11106 ∨ b = 11107 ∨ b = 11108 ∨ b = 11109 ∨ b = 11110 ∨ b = 11111 ∨ b = 11112 ∨ b = 11113 ∨ b = 11114 ∨ b = 11115 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11102
  · exact block_11103
  · exact block_11104
  · exact block_11105
  · exact block_11106
  · exact block_11107
  · exact block_11108
  · exact block_11109
  · exact block_11110
  · exact block_11111
  · exact block_11112
  · exact block_11113
  · exact block_11114
  · exact block_11115

end BFAsymptotic.ExactNode.CachedNode22
