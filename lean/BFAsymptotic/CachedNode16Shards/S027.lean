import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_243 : block 243 = true := by decide +kernel
private theorem block_244 : block 244 = true := by decide +kernel
private theorem block_245 : block 245 = true := by decide +kernel
private theorem block_246 : block 246 = true := by decide +kernel
private theorem block_247 : block 247 = true := by decide +kernel
private theorem block_248 : block 248 = true := by decide +kernel
private theorem block_249 : block 249 = true := by decide +kernel
private theorem block_250 : block 250 = true := by decide +kernel
private theorem block_251 : block 251 = true := by decide +kernel

theorem checked_S027 (b : ℕ) (hl : 243 ≤ b) (hh : b < 252) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 243 ∨ b = 244 ∨ b = 245 ∨ b = 246 ∨ b = 247 ∨ b = 248 ∨ b = 249 ∨ b = 250 ∨ b = 251 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_243
  · exact block_244
  · exact block_245
  · exact block_246
  · exact block_247
  · exact block_248
  · exact block_249
  · exact block_250
  · exact block_251

end BFAsymptotic.ExactNode.CachedNode16
