import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1104 : block 1104 = true := by decide +kernel
private theorem block_1105 : block 1105 = true := by decide +kernel
private theorem block_1106 : block 1106 = true := by decide +kernel
private theorem block_1107 : block 1107 = true := by decide +kernel
private theorem block_1108 : block 1108 = true := by decide +kernel
private theorem block_1109 : block 1109 = true := by decide +kernel
private theorem block_1110 : block 1110 = true := by decide +kernel
private theorem block_1111 : block 1111 = true := by decide +kernel

theorem checked_S138 (b : ℕ) (hl : 1104 ≤ b) (hh : b < 1112) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 1104 ∨ b = 1105 ∨ b = 1106 ∨ b = 1107 ∨ b = 1108 ∨ b = 1109 ∨ b = 1110 ∨ b = 1111 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1104
  · exact block_1105
  · exact block_1106
  · exact block_1107
  · exact block_1108
  · exact block_1109
  · exact block_1110
  · exact block_1111

end BFAsymptotic.ExactNode.CachedNode10
