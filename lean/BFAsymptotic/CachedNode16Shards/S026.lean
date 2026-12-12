import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_234 : block 234 = true := by decide +kernel
private theorem block_235 : block 235 = true := by decide +kernel
private theorem block_236 : block 236 = true := by decide +kernel
private theorem block_237 : block 237 = true := by decide +kernel
private theorem block_238 : block 238 = true := by decide +kernel
private theorem block_239 : block 239 = true := by decide +kernel
private theorem block_240 : block 240 = true := by decide +kernel
private theorem block_241 : block 241 = true := by decide +kernel
private theorem block_242 : block 242 = true := by decide +kernel

theorem checked_S026 (b : ℕ) (hl : 234 ≤ b) (hh : b < 243) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 234 ∨ b = 235 ∨ b = 236 ∨ b = 237 ∨ b = 238 ∨ b = 239 ∨ b = 240 ∨ b = 241 ∨ b = 242 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_234
  · exact block_235
  · exact block_236
  · exact block_237
  · exact block_238
  · exact block_239
  · exact block_240
  · exact block_241
  · exact block_242

end BFAsymptotic.ExactNode.CachedNode16
