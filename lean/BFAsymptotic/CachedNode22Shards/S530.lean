import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7420 : block 7420 = true := by decide +kernel
private theorem block_7421 : block 7421 = true := by decide +kernel
private theorem block_7422 : block 7422 = true := by decide +kernel
private theorem block_7423 : block 7423 = true := by decide +kernel
private theorem block_7424 : block 7424 = true := by decide +kernel
private theorem block_7425 : block 7425 = true := by decide +kernel
private theorem block_7426 : block 7426 = true := by decide +kernel
private theorem block_7427 : block 7427 = true := by decide +kernel
private theorem block_7428 : block 7428 = true := by decide +kernel
private theorem block_7429 : block 7429 = true := by decide +kernel
private theorem block_7430 : block 7430 = true := by decide +kernel
private theorem block_7431 : block 7431 = true := by decide +kernel
private theorem block_7432 : block 7432 = true := by decide +kernel
private theorem block_7433 : block 7433 = true := by decide +kernel

theorem checked_S530 (b : ℕ) (hl : 7420 ≤ b) (hh : b < 7434) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7420 ∨ b = 7421 ∨ b = 7422 ∨ b = 7423 ∨ b = 7424 ∨ b = 7425 ∨ b = 7426 ∨ b = 7427 ∨ b = 7428 ∨ b = 7429 ∨ b = 7430 ∨ b = 7431 ∨ b = 7432 ∨ b = 7433 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7420
  · exact block_7421
  · exact block_7422
  · exact block_7423
  · exact block_7424
  · exact block_7425
  · exact block_7426
  · exact block_7427
  · exact block_7428
  · exact block_7429
  · exact block_7430
  · exact block_7431
  · exact block_7432
  · exact block_7433

end BFAsymptotic.ExactNode.CachedNode22
