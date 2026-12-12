import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_170 : block 170 = true := by decide +kernel
private theorem block_171 : block 171 = true := by decide +kernel
private theorem block_172 : block 172 = true := by decide +kernel
private theorem block_173 : block 173 = true := by decide +kernel
private theorem block_174 : block 174 = true := by decide +kernel
private theorem block_175 : block 175 = true := by decide +kernel
private theorem block_176 : block 176 = true := by decide +kernel
private theorem block_177 : block 177 = true := by decide +kernel
private theorem block_178 : block 178 = true := by decide +kernel
private theorem block_179 : block 179 = true := by decide +kernel

theorem checked_S017 (b : ℕ) (hl : 170 ≤ b) (hh : b < 180) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 170 ∨ b = 171 ∨ b = 172 ∨ b = 173 ∨ b = 174 ∨ b = 175 ∨ b = 176 ∨ b = 177 ∨ b = 178 ∨ b = 179 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_170
  · exact block_171
  · exact block_172
  · exact block_173
  · exact block_174
  · exact block_175
  · exact block_176
  · exact block_177
  · exact block_178
  · exact block_179

end BFAsymptotic.ExactNode.CachedNode11
