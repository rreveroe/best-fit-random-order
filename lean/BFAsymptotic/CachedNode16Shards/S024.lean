import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_216 : block 216 = true := by decide +kernel
private theorem block_217 : block 217 = true := by decide +kernel
private theorem block_218 : block 218 = true := by decide +kernel
private theorem block_219 : block 219 = true := by decide +kernel
private theorem block_220 : block 220 = true := by decide +kernel
private theorem block_221 : block 221 = true := by decide +kernel
private theorem block_222 : block 222 = true := by decide +kernel
private theorem block_223 : block 223 = true := by decide +kernel
private theorem block_224 : block 224 = true := by decide +kernel

theorem checked_S024 (b : ℕ) (hl : 216 ≤ b) (hh : b < 225) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 216 ∨ b = 217 ∨ b = 218 ∨ b = 219 ∨ b = 220 ∨ b = 221 ∨ b = 222 ∨ b = 223 ∨ b = 224 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_216
  · exact block_217
  · exact block_218
  · exact block_219
  · exact block_220
  · exact block_221
  · exact block_222
  · exact block_223
  · exact block_224

end BFAsymptotic.ExactNode.CachedNode16
