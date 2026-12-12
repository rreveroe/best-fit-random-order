import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4424 : block 4424 = true := by decide +kernel
private theorem block_4425 : block 4425 = true := by decide +kernel
private theorem block_4426 : block 4426 = true := by decide +kernel
private theorem block_4427 : block 4427 = true := by decide +kernel
private theorem block_4428 : block 4428 = true := by decide +kernel
private theorem block_4429 : block 4429 = true := by decide +kernel
private theorem block_4430 : block 4430 = true := by decide +kernel
private theorem block_4431 : block 4431 = true := by decide +kernel
private theorem block_4432 : block 4432 = true := by decide +kernel
private theorem block_4433 : block 4433 = true := by decide +kernel
private theorem block_4434 : block 4434 = true := by decide +kernel
private theorem block_4435 : block 4435 = true := by decide +kernel
private theorem block_4436 : block 4436 = true := by decide +kernel
private theorem block_4437 : block 4437 = true := by decide +kernel

theorem checked_S316 (b : ℕ) (hl : 4424 ≤ b) (hh : b < 4438) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4424 ∨ b = 4425 ∨ b = 4426 ∨ b = 4427 ∨ b = 4428 ∨ b = 4429 ∨ b = 4430 ∨ b = 4431 ∨ b = 4432 ∨ b = 4433 ∨ b = 4434 ∨ b = 4435 ∨ b = 4436 ∨ b = 4437 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4424
  · exact block_4425
  · exact block_4426
  · exact block_4427
  · exact block_4428
  · exact block_4429
  · exact block_4430
  · exact block_4431
  · exact block_4432
  · exact block_4433
  · exact block_4434
  · exact block_4435
  · exact block_4436
  · exact block_4437

end BFAsymptotic.ExactNode.CachedNode22
