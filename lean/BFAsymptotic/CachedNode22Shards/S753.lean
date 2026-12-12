import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10542 : block 10542 = true := by decide +kernel
private theorem block_10543 : block 10543 = true := by decide +kernel
private theorem block_10544 : block 10544 = true := by decide +kernel
private theorem block_10545 : block 10545 = true := by decide +kernel
private theorem block_10546 : block 10546 = true := by decide +kernel
private theorem block_10547 : block 10547 = true := by decide +kernel
private theorem block_10548 : block 10548 = true := by decide +kernel
private theorem block_10549 : block 10549 = true := by decide +kernel
private theorem block_10550 : block 10550 = true := by decide +kernel
private theorem block_10551 : block 10551 = true := by decide +kernel
private theorem block_10552 : block 10552 = true := by decide +kernel
private theorem block_10553 : block 10553 = true := by decide +kernel
private theorem block_10554 : block 10554 = true := by decide +kernel
private theorem block_10555 : block 10555 = true := by decide +kernel

theorem checked_S753 (b : ℕ) (hl : 10542 ≤ b) (hh : b < 10556) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10542 ∨ b = 10543 ∨ b = 10544 ∨ b = 10545 ∨ b = 10546 ∨ b = 10547 ∨ b = 10548 ∨ b = 10549 ∨ b = 10550 ∨ b = 10551 ∨ b = 10552 ∨ b = 10553 ∨ b = 10554 ∨ b = 10555 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10542
  · exact block_10543
  · exact block_10544
  · exact block_10545
  · exact block_10546
  · exact block_10547
  · exact block_10548
  · exact block_10549
  · exact block_10550
  · exact block_10551
  · exact block_10552
  · exact block_10553
  · exact block_10554
  · exact block_10555

end BFAsymptotic.ExactNode.CachedNode22
