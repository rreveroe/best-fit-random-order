import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8442 : block 8442 = true := by decide +kernel
private theorem block_8443 : block 8443 = true := by decide +kernel
private theorem block_8444 : block 8444 = true := by decide +kernel
private theorem block_8445 : block 8445 = true := by decide +kernel
private theorem block_8446 : block 8446 = true := by decide +kernel
private theorem block_8447 : block 8447 = true := by decide +kernel
private theorem block_8448 : block 8448 = true := by decide +kernel
private theorem block_8449 : block 8449 = true := by decide +kernel
private theorem block_8450 : block 8450 = true := by decide +kernel
private theorem block_8451 : block 8451 = true := by decide +kernel
private theorem block_8452 : block 8452 = true := by decide +kernel
private theorem block_8453 : block 8453 = true := by decide +kernel
private theorem block_8454 : block 8454 = true := by decide +kernel
private theorem block_8455 : block 8455 = true := by decide +kernel

theorem checked_S603 (b : ℕ) (hl : 8442 ≤ b) (hh : b < 8456) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8442 ∨ b = 8443 ∨ b = 8444 ∨ b = 8445 ∨ b = 8446 ∨ b = 8447 ∨ b = 8448 ∨ b = 8449 ∨ b = 8450 ∨ b = 8451 ∨ b = 8452 ∨ b = 8453 ∨ b = 8454 ∨ b = 8455 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8442
  · exact block_8443
  · exact block_8444
  · exact block_8445
  · exact block_8446
  · exact block_8447
  · exact block_8448
  · exact block_8449
  · exact block_8450
  · exact block_8451
  · exact block_8452
  · exact block_8453
  · exact block_8454
  · exact block_8455

end BFAsymptotic.ExactNode.CachedNode22
