import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_250 : block 250 = true := by decide +kernel
private theorem block_251 : block 251 = true := by decide +kernel
private theorem block_252 : block 252 = true := by decide +kernel
private theorem block_253 : block 253 = true := by decide +kernel
private theorem block_254 : block 254 = true := by decide +kernel
private theorem block_255 : block 255 = true := by decide +kernel
private theorem block_256 : block 256 = true := by decide +kernel
private theorem block_257 : block 257 = true := by decide +kernel
private theorem block_258 : block 258 = true := by decide +kernel
private theorem block_259 : block 259 = true := by decide +kernel

theorem checked_S025 (b : ℕ) (hl : 250 ≤ b) (hh : b < 260) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 250 ∨ b = 251 ∨ b = 252 ∨ b = 253 ∨ b = 254 ∨ b = 255 ∨ b = 256 ∨ b = 257 ∨ b = 258 ∨ b = 259 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_250
  · exact block_251
  · exact block_252
  · exact block_253
  · exact block_254
  · exact block_255
  · exact block_256
  · exact block_257
  · exact block_258
  · exact block_259

end BFAsymptotic.ExactNode.CachedNode12
