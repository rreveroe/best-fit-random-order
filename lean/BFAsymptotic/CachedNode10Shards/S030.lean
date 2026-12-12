import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_240 : block 240 = true := by decide +kernel
private theorem block_241 : block 241 = true := by decide +kernel
private theorem block_242 : block 242 = true := by decide +kernel
private theorem block_243 : block 243 = true := by decide +kernel
private theorem block_244 : block 244 = true := by decide +kernel
private theorem block_245 : block 245 = true := by decide +kernel
private theorem block_246 : block 246 = true := by decide +kernel
private theorem block_247 : block 247 = true := by decide +kernel

theorem checked_S030 (b : ℕ) (hl : 240 ≤ b) (hh : b < 248) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 240 ∨ b = 241 ∨ b = 242 ∨ b = 243 ∨ b = 244 ∨ b = 245 ∨ b = 246 ∨ b = 247 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_240
  · exact block_241
  · exact block_242
  · exact block_243
  · exact block_244
  · exact block_245
  · exact block_246
  · exact block_247

end BFAsymptotic.ExactNode.CachedNode10
