import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_224 : block 224 = true := by decide +kernel
private theorem block_225 : block 225 = true := by decide +kernel
private theorem block_226 : block 226 = true := by decide +kernel
private theorem block_227 : block 227 = true := by decide +kernel
private theorem block_228 : block 228 = true := by decide +kernel
private theorem block_229 : block 229 = true := by decide +kernel
private theorem block_230 : block 230 = true := by decide +kernel
private theorem block_231 : block 231 = true := by decide +kernel
private theorem block_232 : block 232 = true := by decide +kernel
private theorem block_233 : block 233 = true := by decide +kernel
private theorem block_234 : block 234 = true := by decide +kernel
private theorem block_235 : block 235 = true := by decide +kernel
private theorem block_236 : block 236 = true := by decide +kernel
private theorem block_237 : block 237 = true := by decide +kernel

theorem checked_S016 (b : ℕ) (hl : 224 ≤ b) (hh : b < 238) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 224 ∨ b = 225 ∨ b = 226 ∨ b = 227 ∨ b = 228 ∨ b = 229 ∨ b = 230 ∨ b = 231 ∨ b = 232 ∨ b = 233 ∨ b = 234 ∨ b = 235 ∨ b = 236 ∨ b = 237 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_224
  · exact block_225
  · exact block_226
  · exact block_227
  · exact block_228
  · exact block_229
  · exact block_230
  · exact block_231
  · exact block_232
  · exact block_233
  · exact block_234
  · exact block_235
  · exact block_236
  · exact block_237

end BFAsymptotic.ExactNode.CachedNode22
