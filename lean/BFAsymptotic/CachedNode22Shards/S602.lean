import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8428 : block 8428 = true := by decide +kernel
private theorem block_8429 : block 8429 = true := by decide +kernel
private theorem block_8430 : block 8430 = true := by decide +kernel
private theorem block_8431 : block 8431 = true := by decide +kernel
private theorem block_8432 : block 8432 = true := by decide +kernel
private theorem block_8433 : block 8433 = true := by decide +kernel
private theorem block_8434 : block 8434 = true := by decide +kernel
private theorem block_8435 : block 8435 = true := by decide +kernel
private theorem block_8436 : block 8436 = true := by decide +kernel
private theorem block_8437 : block 8437 = true := by decide +kernel
private theorem block_8438 : block 8438 = true := by decide +kernel
private theorem block_8439 : block 8439 = true := by decide +kernel
private theorem block_8440 : block 8440 = true := by decide +kernel
private theorem block_8441 : block 8441 = true := by decide +kernel

theorem checked_S602 (b : ℕ) (hl : 8428 ≤ b) (hh : b < 8442) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8428 ∨ b = 8429 ∨ b = 8430 ∨ b = 8431 ∨ b = 8432 ∨ b = 8433 ∨ b = 8434 ∨ b = 8435 ∨ b = 8436 ∨ b = 8437 ∨ b = 8438 ∨ b = 8439 ∨ b = 8440 ∨ b = 8441 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8428
  · exact block_8429
  · exact block_8430
  · exact block_8431
  · exact block_8432
  · exact block_8433
  · exact block_8434
  · exact block_8435
  · exact block_8436
  · exact block_8437
  · exact block_8438
  · exact block_8439
  · exact block_8440
  · exact block_8441

end BFAsymptotic.ExactNode.CachedNode22
