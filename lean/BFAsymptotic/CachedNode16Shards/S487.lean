import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4383 : block 4383 = true := by decide +kernel
private theorem block_4384 : block 4384 = true := by decide +kernel
private theorem block_4385 : block 4385 = true := by decide +kernel
private theorem block_4386 : block 4386 = true := by decide +kernel
private theorem block_4387 : block 4387 = true := by decide +kernel
private theorem block_4388 : block 4388 = true := by decide +kernel
private theorem block_4389 : block 4389 = true := by decide +kernel
private theorem block_4390 : block 4390 = true := by decide +kernel
private theorem block_4391 : block 4391 = true := by decide +kernel

theorem checked_S487 (b : ℕ) (hl : 4383 ≤ b) (hh : b < 4392) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4383 ∨ b = 4384 ∨ b = 4385 ∨ b = 4386 ∨ b = 4387 ∨ b = 4388 ∨ b = 4389 ∨ b = 4390 ∨ b = 4391 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4383
  · exact block_4384
  · exact block_4385
  · exact block_4386
  · exact block_4387
  · exact block_4388
  · exact block_4389
  · exact block_4390
  · exact block_4391

end BFAsymptotic.ExactNode.CachedNode16
