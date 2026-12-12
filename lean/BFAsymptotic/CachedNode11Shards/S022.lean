import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_220 : block 220 = true := by decide +kernel
private theorem block_221 : block 221 = true := by decide +kernel
private theorem block_222 : block 222 = true := by decide +kernel
private theorem block_223 : block 223 = true := by decide +kernel
private theorem block_224 : block 224 = true := by decide +kernel
private theorem block_225 : block 225 = true := by decide +kernel
private theorem block_226 : block 226 = true := by decide +kernel
private theorem block_227 : block 227 = true := by decide +kernel
private theorem block_228 : block 228 = true := by decide +kernel
private theorem block_229 : block 229 = true := by decide +kernel

theorem checked_S022 (b : ℕ) (hl : 220 ≤ b) (hh : b < 230) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 220 ∨ b = 221 ∨ b = 222 ∨ b = 223 ∨ b = 224 ∨ b = 225 ∨ b = 226 ∨ b = 227 ∨ b = 228 ∨ b = 229 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_220
  · exact block_221
  · exact block_222
  · exact block_223
  · exact block_224
  · exact block_225
  · exact block_226
  · exact block_227
  · exact block_228
  · exact block_229

end BFAsymptotic.ExactNode.CachedNode11
