import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4419 : block 4419 = true := by decide +kernel
private theorem block_4420 : block 4420 = true := by decide +kernel
private theorem block_4421 : block 4421 = true := by decide +kernel
private theorem block_4422 : block 4422 = true := by decide +kernel
private theorem block_4423 : block 4423 = true := by decide +kernel
private theorem block_4424 : block 4424 = true := by decide +kernel
private theorem block_4425 : block 4425 = true := by decide +kernel
private theorem block_4426 : block 4426 = true := by decide +kernel
private theorem block_4427 : block 4427 = true := by decide +kernel

theorem checked_S491 (b : ℕ) (hl : 4419 ≤ b) (hh : b < 4428) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4419 ∨ b = 4420 ∨ b = 4421 ∨ b = 4422 ∨ b = 4423 ∨ b = 4424 ∨ b = 4425 ∨ b = 4426 ∨ b = 4427 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4419
  · exact block_4420
  · exact block_4421
  · exact block_4422
  · exact block_4423
  · exact block_4424
  · exact block_4425
  · exact block_4426
  · exact block_4427

end BFAsymptotic.ExactNode.CachedNode16
