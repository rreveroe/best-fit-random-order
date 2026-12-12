import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10402 : block 10402 = true := by decide +kernel
private theorem block_10403 : block 10403 = true := by decide +kernel
private theorem block_10404 : block 10404 = true := by decide +kernel
private theorem block_10405 : block 10405 = true := by decide +kernel
private theorem block_10406 : block 10406 = true := by decide +kernel
private theorem block_10407 : block 10407 = true := by decide +kernel
private theorem block_10408 : block 10408 = true := by decide +kernel
private theorem block_10409 : block 10409 = true := by decide +kernel
private theorem block_10410 : block 10410 = true := by decide +kernel
private theorem block_10411 : block 10411 = true := by decide +kernel
private theorem block_10412 : block 10412 = true := by decide +kernel
private theorem block_10413 : block 10413 = true := by decide +kernel
private theorem block_10414 : block 10414 = true := by decide +kernel
private theorem block_10415 : block 10415 = true := by decide +kernel

theorem checked_S743 (b : ℕ) (hl : 10402 ≤ b) (hh : b < 10416) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10402 ∨ b = 10403 ∨ b = 10404 ∨ b = 10405 ∨ b = 10406 ∨ b = 10407 ∨ b = 10408 ∨ b = 10409 ∨ b = 10410 ∨ b = 10411 ∨ b = 10412 ∨ b = 10413 ∨ b = 10414 ∨ b = 10415 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10402
  · exact block_10403
  · exact block_10404
  · exact block_10405
  · exact block_10406
  · exact block_10407
  · exact block_10408
  · exact block_10409
  · exact block_10410
  · exact block_10411
  · exact block_10412
  · exact block_10413
  · exact block_10414
  · exact block_10415

end BFAsymptotic.ExactNode.CachedNode22
