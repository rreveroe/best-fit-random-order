import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3240 : block 3240 = true := by decide +kernel
private theorem block_3241 : block 3241 = true := by decide +kernel
private theorem block_3242 : block 3242 = true := by decide +kernel
private theorem block_3243 : block 3243 = true := by decide +kernel
private theorem block_3244 : block 3244 = true := by decide +kernel
private theorem block_3245 : block 3245 = true := by decide +kernel
private theorem block_3246 : block 3246 = true := by decide +kernel
private theorem block_3247 : block 3247 = true := by decide +kernel
private theorem block_3248 : block 3248 = true := by decide +kernel

theorem checked_S360 (b : ℕ) (hl : 3240 ≤ b) (hh : b < 3249) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3240 ∨ b = 3241 ∨ b = 3242 ∨ b = 3243 ∨ b = 3244 ∨ b = 3245 ∨ b = 3246 ∨ b = 3247 ∨ b = 3248 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3240
  · exact block_3241
  · exact block_3242
  · exact block_3243
  · exact block_3244
  · exact block_3245
  · exact block_3246
  · exact block_3247
  · exact block_3248

end BFAsymptotic.ExactNode.CachedNode16
