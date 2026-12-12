import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8554 : block 8554 = true := by decide +kernel
private theorem block_8555 : block 8555 = true := by decide +kernel
private theorem block_8556 : block 8556 = true := by decide +kernel
private theorem block_8557 : block 8557 = true := by decide +kernel
private theorem block_8558 : block 8558 = true := by decide +kernel
private theorem block_8559 : block 8559 = true := by decide +kernel
private theorem block_8560 : block 8560 = true := by decide +kernel
private theorem block_8561 : block 8561 = true := by decide +kernel
private theorem block_8562 : block 8562 = true := by decide +kernel
private theorem block_8563 : block 8563 = true := by decide +kernel
private theorem block_8564 : block 8564 = true := by decide +kernel
private theorem block_8565 : block 8565 = true := by decide +kernel
private theorem block_8566 : block 8566 = true := by decide +kernel
private theorem block_8567 : block 8567 = true := by decide +kernel

theorem checked_S611 (b : ℕ) (hl : 8554 ≤ b) (hh : b < 8568) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8554 ∨ b = 8555 ∨ b = 8556 ∨ b = 8557 ∨ b = 8558 ∨ b = 8559 ∨ b = 8560 ∨ b = 8561 ∨ b = 8562 ∨ b = 8563 ∨ b = 8564 ∨ b = 8565 ∨ b = 8566 ∨ b = 8567 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8554
  · exact block_8555
  · exact block_8556
  · exact block_8557
  · exact block_8558
  · exact block_8559
  · exact block_8560
  · exact block_8561
  · exact block_8562
  · exact block_8563
  · exact block_8564
  · exact block_8565
  · exact block_8566
  · exact block_8567

end BFAsymptotic.ExactNode.CachedNode22
