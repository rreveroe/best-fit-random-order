import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_160 : block 160 = true := by decide +kernel
private theorem block_161 : block 161 = true := by decide +kernel
private theorem block_162 : block 162 = true := by decide +kernel
private theorem block_163 : block 163 = true := by decide +kernel
private theorem block_164 : block 164 = true := by decide +kernel
private theorem block_165 : block 165 = true := by decide +kernel
private theorem block_166 : block 166 = true := by decide +kernel
private theorem block_167 : block 167 = true := by decide +kernel

theorem checked_S020 (b : ℕ) (hl : 160 ≤ b) (hh : b < 168) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 160 ∨ b = 161 ∨ b = 162 ∨ b = 163 ∨ b = 164 ∨ b = 165 ∨ b = 166 ∨ b = 167 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_160
  · exact block_161
  · exact block_162
  · exact block_163
  · exact block_164
  · exact block_165
  · exact block_166
  · exact block_167

end BFAsymptotic.ExactNode.CachedNode10
