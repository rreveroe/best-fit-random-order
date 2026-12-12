import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5404 : block 5404 = true := by decide +kernel
private theorem block_5405 : block 5405 = true := by decide +kernel
private theorem block_5406 : block 5406 = true := by decide +kernel
private theorem block_5407 : block 5407 = true := by decide +kernel
private theorem block_5408 : block 5408 = true := by decide +kernel
private theorem block_5409 : block 5409 = true := by decide +kernel
private theorem block_5410 : block 5410 = true := by decide +kernel
private theorem block_5411 : block 5411 = true := by decide +kernel
private theorem block_5412 : block 5412 = true := by decide +kernel
private theorem block_5413 : block 5413 = true := by decide +kernel
private theorem block_5414 : block 5414 = true := by decide +kernel
private theorem block_5415 : block 5415 = true := by decide +kernel
private theorem block_5416 : block 5416 = true := by decide +kernel
private theorem block_5417 : block 5417 = true := by decide +kernel

theorem checked_S386 (b : ℕ) (hl : 5404 ≤ b) (hh : b < 5418) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5404 ∨ b = 5405 ∨ b = 5406 ∨ b = 5407 ∨ b = 5408 ∨ b = 5409 ∨ b = 5410 ∨ b = 5411 ∨ b = 5412 ∨ b = 5413 ∨ b = 5414 ∨ b = 5415 ∨ b = 5416 ∨ b = 5417 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5404
  · exact block_5405
  · exact block_5406
  · exact block_5407
  · exact block_5408
  · exact block_5409
  · exact block_5410
  · exact block_5411
  · exact block_5412
  · exact block_5413
  · exact block_5414
  · exact block_5415
  · exact block_5416
  · exact block_5417

end BFAsymptotic.ExactNode.CachedNode22
