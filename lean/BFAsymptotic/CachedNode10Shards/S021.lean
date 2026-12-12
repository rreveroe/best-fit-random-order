import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_168 : block 168 = true := by decide +kernel
private theorem block_169 : block 169 = true := by decide +kernel
private theorem block_170 : block 170 = true := by decide +kernel
private theorem block_171 : block 171 = true := by decide +kernel
private theorem block_172 : block 172 = true := by decide +kernel
private theorem block_173 : block 173 = true := by decide +kernel
private theorem block_174 : block 174 = true := by decide +kernel
private theorem block_175 : block 175 = true := by decide +kernel

theorem checked_S021 (b : ℕ) (hl : 168 ≤ b) (hh : b < 176) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 168 ∨ b = 169 ∨ b = 170 ∨ b = 171 ∨ b = 172 ∨ b = 173 ∨ b = 174 ∨ b = 175 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_168
  · exact block_169
  · exact block_170
  · exact block_171
  · exact block_172
  · exact block_173
  · exact block_174
  · exact block_175

end BFAsymptotic.ExactNode.CachedNode10
