import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3213 : block 3213 = true := by decide +kernel
private theorem block_3214 : block 3214 = true := by decide +kernel
private theorem block_3215 : block 3215 = true := by decide +kernel
private theorem block_3216 : block 3216 = true := by decide +kernel
private theorem block_3217 : block 3217 = true := by decide +kernel
private theorem block_3218 : block 3218 = true := by decide +kernel
private theorem block_3219 : block 3219 = true := by decide +kernel
private theorem block_3220 : block 3220 = true := by decide +kernel
private theorem block_3221 : block 3221 = true := by decide +kernel

theorem checked_S357 (b : ℕ) (hl : 3213 ≤ b) (hh : b < 3222) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3213 ∨ b = 3214 ∨ b = 3215 ∨ b = 3216 ∨ b = 3217 ∨ b = 3218 ∨ b = 3219 ∨ b = 3220 ∨ b = 3221 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3213
  · exact block_3214
  · exact block_3215
  · exact block_3216
  · exact block_3217
  · exact block_3218
  · exact block_3219
  · exact block_3220
  · exact block_3221

end BFAsymptotic.ExactNode.CachedNode16
