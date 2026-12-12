import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_135 : block 135 = true := by decide +kernel
private theorem block_136 : block 136 = true := by decide +kernel
private theorem block_137 : block 137 = true := by decide +kernel
private theorem block_138 : block 138 = true := by decide +kernel
private theorem block_139 : block 139 = true := by decide +kernel
private theorem block_140 : block 140 = true := by decide +kernel
private theorem block_141 : block 141 = true := by decide +kernel
private theorem block_142 : block 142 = true := by decide +kernel
private theorem block_143 : block 143 = true := by decide +kernel

theorem checked_S015 (b : ℕ) (hl : 135 ≤ b) (hh : b < 144) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 135 ∨ b = 136 ∨ b = 137 ∨ b = 138 ∨ b = 139 ∨ b = 140 ∨ b = 141 ∨ b = 142 ∨ b = 143 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_135
  · exact block_136
  · exact block_137
  · exact block_138
  · exact block_139
  · exact block_140
  · exact block_141
  · exact block_142
  · exact block_143

end BFAsymptotic.ExactNode.CachedNode16
