import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6426 : block 6426 = true := by decide +kernel
private theorem block_6427 : block 6427 = true := by decide +kernel
private theorem block_6428 : block 6428 = true := by decide +kernel
private theorem block_6429 : block 6429 = true := by decide +kernel
private theorem block_6430 : block 6430 = true := by decide +kernel
private theorem block_6431 : block 6431 = true := by decide +kernel
private theorem block_6432 : block 6432 = true := by decide +kernel
private theorem block_6433 : block 6433 = true := by decide +kernel
private theorem block_6434 : block 6434 = true := by decide +kernel
private theorem block_6435 : block 6435 = true := by decide +kernel
private theorem block_6436 : block 6436 = true := by decide +kernel
private theorem block_6437 : block 6437 = true := by decide +kernel
private theorem block_6438 : block 6438 = true := by decide +kernel
private theorem block_6439 : block 6439 = true := by decide +kernel

theorem checked_S459 (b : ℕ) (hl : 6426 ≤ b) (hh : b < 6440) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6426 ∨ b = 6427 ∨ b = 6428 ∨ b = 6429 ∨ b = 6430 ∨ b = 6431 ∨ b = 6432 ∨ b = 6433 ∨ b = 6434 ∨ b = 6435 ∨ b = 6436 ∨ b = 6437 ∨ b = 6438 ∨ b = 6439 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6426
  · exact block_6427
  · exact block_6428
  · exact block_6429
  · exact block_6430
  · exact block_6431
  · exact block_6432
  · exact block_6433
  · exact block_6434
  · exact block_6435
  · exact block_6436
  · exact block_6437
  · exact block_6438
  · exact block_6439

end BFAsymptotic.ExactNode.CachedNode22
