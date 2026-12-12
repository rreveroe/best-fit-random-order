import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9422 : block 9422 = true := by decide +kernel
private theorem block_9423 : block 9423 = true := by decide +kernel
private theorem block_9424 : block 9424 = true := by decide +kernel
private theorem block_9425 : block 9425 = true := by decide +kernel
private theorem block_9426 : block 9426 = true := by decide +kernel
private theorem block_9427 : block 9427 = true := by decide +kernel
private theorem block_9428 : block 9428 = true := by decide +kernel
private theorem block_9429 : block 9429 = true := by decide +kernel
private theorem block_9430 : block 9430 = true := by decide +kernel
private theorem block_9431 : block 9431 = true := by decide +kernel
private theorem block_9432 : block 9432 = true := by decide +kernel
private theorem block_9433 : block 9433 = true := by decide +kernel
private theorem block_9434 : block 9434 = true := by decide +kernel
private theorem block_9435 : block 9435 = true := by decide +kernel

theorem checked_S673 (b : ℕ) (hl : 9422 ≤ b) (hh : b < 9436) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9422 ∨ b = 9423 ∨ b = 9424 ∨ b = 9425 ∨ b = 9426 ∨ b = 9427 ∨ b = 9428 ∨ b = 9429 ∨ b = 9430 ∨ b = 9431 ∨ b = 9432 ∨ b = 9433 ∨ b = 9434 ∨ b = 9435 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9422
  · exact block_9423
  · exact block_9424
  · exact block_9425
  · exact block_9426
  · exact block_9427
  · exact block_9428
  · exact block_9429
  · exact block_9430
  · exact block_9431
  · exact block_9432
  · exact block_9433
  · exact block_9434
  · exact block_9435

end BFAsymptotic.ExactNode.CachedNode22
