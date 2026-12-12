import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4410 : block 4410 = true := by decide +kernel
private theorem block_4411 : block 4411 = true := by decide +kernel
private theorem block_4412 : block 4412 = true := by decide +kernel
private theorem block_4413 : block 4413 = true := by decide +kernel
private theorem block_4414 : block 4414 = true := by decide +kernel
private theorem block_4415 : block 4415 = true := by decide +kernel
private theorem block_4416 : block 4416 = true := by decide +kernel
private theorem block_4417 : block 4417 = true := by decide +kernel
private theorem block_4418 : block 4418 = true := by decide +kernel
private theorem block_4419 : block 4419 = true := by decide +kernel
private theorem block_4420 : block 4420 = true := by decide +kernel
private theorem block_4421 : block 4421 = true := by decide +kernel
private theorem block_4422 : block 4422 = true := by decide +kernel
private theorem block_4423 : block 4423 = true := by decide +kernel

theorem checked_S315 (b : ℕ) (hl : 4410 ≤ b) (hh : b < 4424) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4410 ∨ b = 4411 ∨ b = 4412 ∨ b = 4413 ∨ b = 4414 ∨ b = 4415 ∨ b = 4416 ∨ b = 4417 ∨ b = 4418 ∨ b = 4419 ∨ b = 4420 ∨ b = 4421 ∨ b = 4422 ∨ b = 4423 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4410
  · exact block_4411
  · exact block_4412
  · exact block_4413
  · exact block_4414
  · exact block_4415
  · exact block_4416
  · exact block_4417
  · exact block_4418
  · exact block_4419
  · exact block_4420
  · exact block_4421
  · exact block_4422
  · exact block_4423

end BFAsymptotic.ExactNode.CachedNode22
