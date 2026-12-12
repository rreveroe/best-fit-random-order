import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4382 : block 4382 = true := by decide +kernel
private theorem block_4383 : block 4383 = true := by decide +kernel
private theorem block_4384 : block 4384 = true := by decide +kernel
private theorem block_4385 : block 4385 = true := by decide +kernel
private theorem block_4386 : block 4386 = true := by decide +kernel
private theorem block_4387 : block 4387 = true := by decide +kernel
private theorem block_4388 : block 4388 = true := by decide +kernel
private theorem block_4389 : block 4389 = true := by decide +kernel
private theorem block_4390 : block 4390 = true := by decide +kernel
private theorem block_4391 : block 4391 = true := by decide +kernel
private theorem block_4392 : block 4392 = true := by decide +kernel
private theorem block_4393 : block 4393 = true := by decide +kernel
private theorem block_4394 : block 4394 = true := by decide +kernel
private theorem block_4395 : block 4395 = true := by decide +kernel

theorem checked_S313 (b : ℕ) (hl : 4382 ≤ b) (hh : b < 4396) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4382 ∨ b = 4383 ∨ b = 4384 ∨ b = 4385 ∨ b = 4386 ∨ b = 4387 ∨ b = 4388 ∨ b = 4389 ∨ b = 4390 ∨ b = 4391 ∨ b = 4392 ∨ b = 4393 ∨ b = 4394 ∨ b = 4395 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4382
  · exact block_4383
  · exact block_4384
  · exact block_4385
  · exact block_4386
  · exact block_4387
  · exact block_4388
  · exact block_4389
  · exact block_4390
  · exact block_4391
  · exact block_4392
  · exact block_4393
  · exact block_4394
  · exact block_4395

end BFAsymptotic.ExactNode.CachedNode22
