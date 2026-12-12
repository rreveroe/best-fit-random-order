import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4320 : block 4320 = true := by decide +kernel
private theorem block_4321 : block 4321 = true := by decide +kernel
private theorem block_4322 : block 4322 = true := by decide +kernel
private theorem block_4323 : block 4323 = true := by decide +kernel
private theorem block_4324 : block 4324 = true := by decide +kernel
private theorem block_4325 : block 4325 = true := by decide +kernel
private theorem block_4326 : block 4326 = true := by decide +kernel
private theorem block_4327 : block 4327 = true := by decide +kernel
private theorem block_4328 : block 4328 = true := by decide +kernel

theorem checked_S480 (b : ℕ) (hl : 4320 ≤ b) (hh : b < 4329) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4320 ∨ b = 4321 ∨ b = 4322 ∨ b = 4323 ∨ b = 4324 ∨ b = 4325 ∨ b = 4326 ∨ b = 4327 ∨ b = 4328 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4320
  · exact block_4321
  · exact block_4322
  · exact block_4323
  · exact block_4324
  · exact block_4325
  · exact block_4326
  · exact block_4327
  · exact block_4328

end BFAsymptotic.ExactNode.CachedNode16
