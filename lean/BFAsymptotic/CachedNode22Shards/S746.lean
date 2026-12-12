import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10444 : block 10444 = true := by decide +kernel
private theorem block_10445 : block 10445 = true := by decide +kernel
private theorem block_10446 : block 10446 = true := by decide +kernel
private theorem block_10447 : block 10447 = true := by decide +kernel
private theorem block_10448 : block 10448 = true := by decide +kernel
private theorem block_10449 : block 10449 = true := by decide +kernel
private theorem block_10450 : block 10450 = true := by decide +kernel
private theorem block_10451 : block 10451 = true := by decide +kernel
private theorem block_10452 : block 10452 = true := by decide +kernel
private theorem block_10453 : block 10453 = true := by decide +kernel
private theorem block_10454 : block 10454 = true := by decide +kernel
private theorem block_10455 : block 10455 = true := by decide +kernel
private theorem block_10456 : block 10456 = true := by decide +kernel
private theorem block_10457 : block 10457 = true := by decide +kernel

theorem checked_S746 (b : ℕ) (hl : 10444 ≤ b) (hh : b < 10458) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10444 ∨ b = 10445 ∨ b = 10446 ∨ b = 10447 ∨ b = 10448 ∨ b = 10449 ∨ b = 10450 ∨ b = 10451 ∨ b = 10452 ∨ b = 10453 ∨ b = 10454 ∨ b = 10455 ∨ b = 10456 ∨ b = 10457 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10444
  · exact block_10445
  · exact block_10446
  · exact block_10447
  · exact block_10448
  · exact block_10449
  · exact block_10450
  · exact block_10451
  · exact block_10452
  · exact block_10453
  · exact block_10454
  · exact block_10455
  · exact block_10456
  · exact block_10457

end BFAsymptotic.ExactNode.CachedNode22
