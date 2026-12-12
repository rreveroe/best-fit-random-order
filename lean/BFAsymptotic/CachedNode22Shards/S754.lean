import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10556 : block 10556 = true := by decide +kernel
private theorem block_10557 : block 10557 = true := by decide +kernel
private theorem block_10558 : block 10558 = true := by decide +kernel
private theorem block_10559 : block 10559 = true := by decide +kernel
private theorem block_10560 : block 10560 = true := by decide +kernel
private theorem block_10561 : block 10561 = true := by decide +kernel
private theorem block_10562 : block 10562 = true := by decide +kernel
private theorem block_10563 : block 10563 = true := by decide +kernel
private theorem block_10564 : block 10564 = true := by decide +kernel
private theorem block_10565 : block 10565 = true := by decide +kernel
private theorem block_10566 : block 10566 = true := by decide +kernel
private theorem block_10567 : block 10567 = true := by decide +kernel
private theorem block_10568 : block 10568 = true := by decide +kernel
private theorem block_10569 : block 10569 = true := by decide +kernel

theorem checked_S754 (b : ℕ) (hl : 10556 ≤ b) (hh : b < 10570) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10556 ∨ b = 10557 ∨ b = 10558 ∨ b = 10559 ∨ b = 10560 ∨ b = 10561 ∨ b = 10562 ∨ b = 10563 ∨ b = 10564 ∨ b = 10565 ∨ b = 10566 ∨ b = 10567 ∨ b = 10568 ∨ b = 10569 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10556
  · exact block_10557
  · exact block_10558
  · exact block_10559
  · exact block_10560
  · exact block_10561
  · exact block_10562
  · exact block_10563
  · exact block_10564
  · exact block_10565
  · exact block_10566
  · exact block_10567
  · exact block_10568
  · exact block_10569

end BFAsymptotic.ExactNode.CachedNode22
