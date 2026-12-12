import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1107 : block 1107 = true := by decide +kernel
private theorem block_1108 : block 1108 = true := by decide +kernel
private theorem block_1109 : block 1109 = true := by decide +kernel
private theorem block_1110 : block 1110 = true := by decide +kernel
private theorem block_1111 : block 1111 = true := by decide +kernel
private theorem block_1112 : block 1112 = true := by decide +kernel
private theorem block_1113 : block 1113 = true := by decide +kernel
private theorem block_1114 : block 1114 = true := by decide +kernel
private theorem block_1115 : block 1115 = true := by decide +kernel

theorem checked_S123 (b : ℕ) (hl : 1107 ≤ b) (hh : b < 1116) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1107 ∨ b = 1108 ∨ b = 1109 ∨ b = 1110 ∨ b = 1111 ∨ b = 1112 ∨ b = 1113 ∨ b = 1114 ∨ b = 1115 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1107
  · exact block_1108
  · exact block_1109
  · exact block_1110
  · exact block_1111
  · exact block_1112
  · exact block_1113
  · exact block_1114
  · exact block_1115

end BFAsymptotic.ExactNode.CachedNode16
