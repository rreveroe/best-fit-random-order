import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_130 : block 130 = true := by decide +kernel
private theorem block_131 : block 131 = true := by decide +kernel
private theorem block_132 : block 132 = true := by decide +kernel
private theorem block_133 : block 133 = true := by decide +kernel
private theorem block_134 : block 134 = true := by decide +kernel
private theorem block_135 : block 135 = true := by decide +kernel
private theorem block_136 : block 136 = true := by decide +kernel
private theorem block_137 : block 137 = true := by decide +kernel
private theorem block_138 : block 138 = true := by decide +kernel
private theorem block_139 : block 139 = true := by decide +kernel

theorem checked_S013 (b : ℕ) (hl : 130 ≤ b) (hh : b < 140) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 130 ∨ b = 131 ∨ b = 132 ∨ b = 133 ∨ b = 134 ∨ b = 135 ∨ b = 136 ∨ b = 137 ∨ b = 138 ∨ b = 139 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_130
  · exact block_131
  · exact block_132
  · exact block_133
  · exact block_134
  · exact block_135
  · exact block_136
  · exact block_137
  · exact block_138
  · exact block_139

end BFAsymptotic.ExactNode.CachedNode11
