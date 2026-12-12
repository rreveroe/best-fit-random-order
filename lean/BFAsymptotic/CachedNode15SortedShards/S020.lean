import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_140 : block 140 = true := by decide +kernel
private theorem block_141 : block 141 = true := by decide +kernel
private theorem block_142 : block 142 = true := by decide +kernel
private theorem block_143 : block 143 = true := by decide +kernel
private theorem block_144 : block 144 = true := by decide +kernel
private theorem block_145 : block 145 = true := by decide +kernel
private theorem block_146 : block 146 = true := by decide +kernel

theorem checked_S020 (b : ℕ) (hl : 140 ≤ b) (hh : b < 147) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 140 ∨ b = 141 ∨ b = 142 ∨ b = 143 ∨ b = 144 ∨ b = 145 ∨ b = 146 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_140
  · exact block_141
  · exact block_142
  · exact block_143
  · exact block_144
  · exact block_145
  · exact block_146

end BFAsymptotic.ExactNode.CachedNode15Sorted
