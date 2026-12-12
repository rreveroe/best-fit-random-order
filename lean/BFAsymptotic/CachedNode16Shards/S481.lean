import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4329 : block 4329 = true := by decide +kernel
private theorem block_4330 : block 4330 = true := by decide +kernel
private theorem block_4331 : block 4331 = true := by decide +kernel
private theorem block_4332 : block 4332 = true := by decide +kernel
private theorem block_4333 : block 4333 = true := by decide +kernel
private theorem block_4334 : block 4334 = true := by decide +kernel
private theorem block_4335 : block 4335 = true := by decide +kernel
private theorem block_4336 : block 4336 = true := by decide +kernel
private theorem block_4337 : block 4337 = true := by decide +kernel

theorem checked_S481 (b : ℕ) (hl : 4329 ≤ b) (hh : b < 4338) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4329 ∨ b = 4330 ∨ b = 4331 ∨ b = 4332 ∨ b = 4333 ∨ b = 4334 ∨ b = 4335 ∨ b = 4336 ∨ b = 4337 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4329
  · exact block_4330
  · exact block_4331
  · exact block_4332
  · exact block_4333
  · exact block_4334
  · exact block_4335
  · exact block_4336
  · exact block_4337

end BFAsymptotic.ExactNode.CachedNode16
