import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_208 : block 208 = true := by decide +kernel
private theorem block_209 : block 209 = true := by decide +kernel
private theorem block_210 : block 210 = true := by decide +kernel
private theorem block_211 : block 211 = true := by decide +kernel
private theorem block_212 : block 212 = true := by decide +kernel
private theorem block_213 : block 213 = true := by decide +kernel
private theorem block_214 : block 214 = true := by decide +kernel
private theorem block_215 : block 215 = true := by decide +kernel

theorem checked_S026 (b : ℕ) (hl : 208 ≤ b) (hh : b < 216) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 208 ∨ b = 209 ∨ b = 210 ∨ b = 211 ∨ b = 212 ∨ b = 213 ∨ b = 214 ∨ b = 215 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_208
  · exact block_209
  · exact block_210
  · exact block_211
  · exact block_212
  · exact block_213
  · exact block_214
  · exact block_215

end BFAsymptotic.ExactNode.CachedNode10
