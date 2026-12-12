import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7406 : block 7406 = true := by decide +kernel
private theorem block_7407 : block 7407 = true := by decide +kernel
private theorem block_7408 : block 7408 = true := by decide +kernel
private theorem block_7409 : block 7409 = true := by decide +kernel
private theorem block_7410 : block 7410 = true := by decide +kernel
private theorem block_7411 : block 7411 = true := by decide +kernel
private theorem block_7412 : block 7412 = true := by decide +kernel
private theorem block_7413 : block 7413 = true := by decide +kernel
private theorem block_7414 : block 7414 = true := by decide +kernel
private theorem block_7415 : block 7415 = true := by decide +kernel
private theorem block_7416 : block 7416 = true := by decide +kernel
private theorem block_7417 : block 7417 = true := by decide +kernel
private theorem block_7418 : block 7418 = true := by decide +kernel
private theorem block_7419 : block 7419 = true := by decide +kernel

theorem checked_S529 (b : ℕ) (hl : 7406 ≤ b) (hh : b < 7420) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7406 ∨ b = 7407 ∨ b = 7408 ∨ b = 7409 ∨ b = 7410 ∨ b = 7411 ∨ b = 7412 ∨ b = 7413 ∨ b = 7414 ∨ b = 7415 ∨ b = 7416 ∨ b = 7417 ∨ b = 7418 ∨ b = 7419 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7406
  · exact block_7407
  · exact block_7408
  · exact block_7409
  · exact block_7410
  · exact block_7411
  · exact block_7412
  · exact block_7413
  · exact block_7414
  · exact block_7415
  · exact block_7416
  · exact block_7417
  · exact block_7418
  · exact block_7419

end BFAsymptotic.ExactNode.CachedNode22
