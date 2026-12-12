import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_230 : block 230 = true := by decide +kernel
private theorem block_231 : block 231 = true := by decide +kernel
private theorem block_232 : block 232 = true := by decide +kernel
private theorem block_233 : block 233 = true := by decide +kernel
private theorem block_234 : block 234 = true := by decide +kernel
private theorem block_235 : block 235 = true := by decide +kernel
private theorem block_236 : block 236 = true := by decide +kernel
private theorem block_237 : block 237 = true := by decide +kernel
private theorem block_238 : block 238 = true := by decide +kernel
private theorem block_239 : block 239 = true := by decide +kernel

theorem checked_S023 (b : ℕ) (hl : 230 ≤ b) (hh : b < 240) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 230 ∨ b = 231 ∨ b = 232 ∨ b = 233 ∨ b = 234 ∨ b = 235 ∨ b = 236 ∨ b = 237 ∨ b = 238 ∨ b = 239 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_230
  · exact block_231
  · exact block_232
  · exact block_233
  · exact block_234
  · exact block_235
  · exact block_236
  · exact block_237
  · exact block_238
  · exact block_239

end BFAsymptotic.ExactNode.CachedNode12
