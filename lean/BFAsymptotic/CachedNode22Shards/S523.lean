import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7322 : block 7322 = true := by decide +kernel
private theorem block_7323 : block 7323 = true := by decide +kernel
private theorem block_7324 : block 7324 = true := by decide +kernel
private theorem block_7325 : block 7325 = true := by decide +kernel
private theorem block_7326 : block 7326 = true := by decide +kernel
private theorem block_7327 : block 7327 = true := by decide +kernel
private theorem block_7328 : block 7328 = true := by decide +kernel
private theorem block_7329 : block 7329 = true := by decide +kernel
private theorem block_7330 : block 7330 = true := by decide +kernel
private theorem block_7331 : block 7331 = true := by decide +kernel
private theorem block_7332 : block 7332 = true := by decide +kernel
private theorem block_7333 : block 7333 = true := by decide +kernel
private theorem block_7334 : block 7334 = true := by decide +kernel
private theorem block_7335 : block 7335 = true := by decide +kernel

theorem checked_S523 (b : ℕ) (hl : 7322 ≤ b) (hh : b < 7336) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7322 ∨ b = 7323 ∨ b = 7324 ∨ b = 7325 ∨ b = 7326 ∨ b = 7327 ∨ b = 7328 ∨ b = 7329 ∨ b = 7330 ∨ b = 7331 ∨ b = 7332 ∨ b = 7333 ∨ b = 7334 ∨ b = 7335 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7322
  · exact block_7323
  · exact block_7324
  · exact block_7325
  · exact block_7326
  · exact block_7327
  · exact block_7328
  · exact block_7329
  · exact block_7330
  · exact block_7331
  · exact block_7332
  · exact block_7333
  · exact block_7334
  · exact block_7335

end BFAsymptotic.ExactNode.CachedNode22
