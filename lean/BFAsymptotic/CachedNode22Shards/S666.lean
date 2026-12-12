import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9324 : block 9324 = true := by decide +kernel
private theorem block_9325 : block 9325 = true := by decide +kernel
private theorem block_9326 : block 9326 = true := by decide +kernel
private theorem block_9327 : block 9327 = true := by decide +kernel
private theorem block_9328 : block 9328 = true := by decide +kernel
private theorem block_9329 : block 9329 = true := by decide +kernel
private theorem block_9330 : block 9330 = true := by decide +kernel
private theorem block_9331 : block 9331 = true := by decide +kernel
private theorem block_9332 : block 9332 = true := by decide +kernel
private theorem block_9333 : block 9333 = true := by decide +kernel
private theorem block_9334 : block 9334 = true := by decide +kernel
private theorem block_9335 : block 9335 = true := by decide +kernel
private theorem block_9336 : block 9336 = true := by decide +kernel
private theorem block_9337 : block 9337 = true := by decide +kernel

theorem checked_S666 (b : ℕ) (hl : 9324 ≤ b) (hh : b < 9338) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9324 ∨ b = 9325 ∨ b = 9326 ∨ b = 9327 ∨ b = 9328 ∨ b = 9329 ∨ b = 9330 ∨ b = 9331 ∨ b = 9332 ∨ b = 9333 ∨ b = 9334 ∨ b = 9335 ∨ b = 9336 ∨ b = 9337 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9324
  · exact block_9325
  · exact block_9326
  · exact block_9327
  · exact block_9328
  · exact block_9329
  · exact block_9330
  · exact block_9331
  · exact block_9332
  · exact block_9333
  · exact block_9334
  · exact block_9335
  · exact block_9336
  · exact block_9337

end BFAsymptotic.ExactNode.CachedNode22
