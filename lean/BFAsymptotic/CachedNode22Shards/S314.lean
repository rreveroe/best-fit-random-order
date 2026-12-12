import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4396 : block 4396 = true := by decide +kernel
private theorem block_4397 : block 4397 = true := by decide +kernel
private theorem block_4398 : block 4398 = true := by decide +kernel
private theorem block_4399 : block 4399 = true := by decide +kernel
private theorem block_4400 : block 4400 = true := by decide +kernel
private theorem block_4401 : block 4401 = true := by decide +kernel
private theorem block_4402 : block 4402 = true := by decide +kernel
private theorem block_4403 : block 4403 = true := by decide +kernel
private theorem block_4404 : block 4404 = true := by decide +kernel
private theorem block_4405 : block 4405 = true := by decide +kernel
private theorem block_4406 : block 4406 = true := by decide +kernel
private theorem block_4407 : block 4407 = true := by decide +kernel
private theorem block_4408 : block 4408 = true := by decide +kernel
private theorem block_4409 : block 4409 = true := by decide +kernel

theorem checked_S314 (b : ℕ) (hl : 4396 ≤ b) (hh : b < 4410) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4396 ∨ b = 4397 ∨ b = 4398 ∨ b = 4399 ∨ b = 4400 ∨ b = 4401 ∨ b = 4402 ∨ b = 4403 ∨ b = 4404 ∨ b = 4405 ∨ b = 4406 ∨ b = 4407 ∨ b = 4408 ∨ b = 4409 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4396
  · exact block_4397
  · exact block_4398
  · exact block_4399
  · exact block_4400
  · exact block_4401
  · exact block_4402
  · exact block_4403
  · exact block_4404
  · exact block_4405
  · exact block_4406
  · exact block_4407
  · exact block_4408
  · exact block_4409

end BFAsymptotic.ExactNode.CachedNode22
