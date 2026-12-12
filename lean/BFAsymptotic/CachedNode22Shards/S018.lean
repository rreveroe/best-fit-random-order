import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_252 : block 252 = true := by decide +kernel
private theorem block_253 : block 253 = true := by decide +kernel
private theorem block_254 : block 254 = true := by decide +kernel
private theorem block_255 : block 255 = true := by decide +kernel
private theorem block_256 : block 256 = true := by decide +kernel
private theorem block_257 : block 257 = true := by decide +kernel
private theorem block_258 : block 258 = true := by decide +kernel
private theorem block_259 : block 259 = true := by decide +kernel
private theorem block_260 : block 260 = true := by decide +kernel
private theorem block_261 : block 261 = true := by decide +kernel
private theorem block_262 : block 262 = true := by decide +kernel
private theorem block_263 : block 263 = true := by decide +kernel
private theorem block_264 : block 264 = true := by decide +kernel
private theorem block_265 : block 265 = true := by decide +kernel

theorem checked_S018 (b : ℕ) (hl : 252 ≤ b) (hh : b < 266) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 252 ∨ b = 253 ∨ b = 254 ∨ b = 255 ∨ b = 256 ∨ b = 257 ∨ b = 258 ∨ b = 259 ∨ b = 260 ∨ b = 261 ∨ b = 262 ∨ b = 263 ∨ b = 264 ∨ b = 265 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_252
  · exact block_253
  · exact block_254
  · exact block_255
  · exact block_256
  · exact block_257
  · exact block_258
  · exact block_259
  · exact block_260
  · exact block_261
  · exact block_262
  · exact block_263
  · exact block_264
  · exact block_265

end BFAsymptotic.ExactNode.CachedNode22
