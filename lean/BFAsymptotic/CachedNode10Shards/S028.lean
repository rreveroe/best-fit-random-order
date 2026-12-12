import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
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

theorem checked_S028 (b : ℕ) (hl : 224 ≤ b) (hh : b < 232) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 224 ∨ b = 225 ∨ b = 226 ∨ b = 227 ∨ b = 228 ∨ b = 229 ∨ b = 230 ∨ b = 231 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_224
  · exact block_225
  · exact block_226
  · exact block_227
  · exact block_228
  · exact block_229
  · exact block_230
  · exact block_231

end BFAsymptotic.ExactNode.CachedNode10
