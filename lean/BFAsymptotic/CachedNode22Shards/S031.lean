import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_434 : block 434 = true := by decide +kernel
private theorem block_435 : block 435 = true := by decide +kernel
private theorem block_436 : block 436 = true := by decide +kernel
private theorem block_437 : block 437 = true := by decide +kernel
private theorem block_438 : block 438 = true := by decide +kernel
private theorem block_439 : block 439 = true := by decide +kernel
private theorem block_440 : block 440 = true := by decide +kernel
private theorem block_441 : block 441 = true := by decide +kernel
private theorem block_442 : block 442 = true := by decide +kernel
private theorem block_443 : block 443 = true := by decide +kernel
private theorem block_444 : block 444 = true := by decide +kernel
private theorem block_445 : block 445 = true := by decide +kernel
private theorem block_446 : block 446 = true := by decide +kernel
private theorem block_447 : block 447 = true := by decide +kernel

theorem checked_S031 (b : ℕ) (hl : 434 ≤ b) (hh : b < 448) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 434 ∨ b = 435 ∨ b = 436 ∨ b = 437 ∨ b = 438 ∨ b = 439 ∨ b = 440 ∨ b = 441 ∨ b = 442 ∨ b = 443 ∨ b = 444 ∨ b = 445 ∨ b = 446 ∨ b = 447 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_434
  · exact block_435
  · exact block_436
  · exact block_437
  · exact block_438
  · exact block_439
  · exact block_440
  · exact block_441
  · exact block_442
  · exact block_443
  · exact block_444
  · exact block_445
  · exact block_446
  · exact block_447

end BFAsymptotic.ExactNode.CachedNode22
