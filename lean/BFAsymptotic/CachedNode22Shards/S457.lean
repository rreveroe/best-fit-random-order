import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6398 : block 6398 = true := by decide +kernel
private theorem block_6399 : block 6399 = true := by decide +kernel
private theorem block_6400 : block 6400 = true := by decide +kernel
private theorem block_6401 : block 6401 = true := by decide +kernel
private theorem block_6402 : block 6402 = true := by decide +kernel
private theorem block_6403 : block 6403 = true := by decide +kernel
private theorem block_6404 : block 6404 = true := by decide +kernel
private theorem block_6405 : block 6405 = true := by decide +kernel
private theorem block_6406 : block 6406 = true := by decide +kernel
private theorem block_6407 : block 6407 = true := by decide +kernel
private theorem block_6408 : block 6408 = true := by decide +kernel
private theorem block_6409 : block 6409 = true := by decide +kernel
private theorem block_6410 : block 6410 = true := by decide +kernel
private theorem block_6411 : block 6411 = true := by decide +kernel

theorem checked_S457 (b : ℕ) (hl : 6398 ≤ b) (hh : b < 6412) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6398 ∨ b = 6399 ∨ b = 6400 ∨ b = 6401 ∨ b = 6402 ∨ b = 6403 ∨ b = 6404 ∨ b = 6405 ∨ b = 6406 ∨ b = 6407 ∨ b = 6408 ∨ b = 6409 ∨ b = 6410 ∨ b = 6411 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6398
  · exact block_6399
  · exact block_6400
  · exact block_6401
  · exact block_6402
  · exact block_6403
  · exact block_6404
  · exact block_6405
  · exact block_6406
  · exact block_6407
  · exact block_6408
  · exact block_6409
  · exact block_6410
  · exact block_6411

end BFAsymptotic.ExactNode.CachedNode22
