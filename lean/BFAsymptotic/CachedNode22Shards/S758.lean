import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10612 : block 10612 = true := by decide +kernel
private theorem block_10613 : block 10613 = true := by decide +kernel
private theorem block_10614 : block 10614 = true := by decide +kernel
private theorem block_10615 : block 10615 = true := by decide +kernel
private theorem block_10616 : block 10616 = true := by decide +kernel
private theorem block_10617 : block 10617 = true := by decide +kernel
private theorem block_10618 : block 10618 = true := by decide +kernel
private theorem block_10619 : block 10619 = true := by decide +kernel
private theorem block_10620 : block 10620 = true := by decide +kernel
private theorem block_10621 : block 10621 = true := by decide +kernel
private theorem block_10622 : block 10622 = true := by decide +kernel
private theorem block_10623 : block 10623 = true := by decide +kernel
private theorem block_10624 : block 10624 = true := by decide +kernel
private theorem block_10625 : block 10625 = true := by decide +kernel

theorem checked_S758 (b : ℕ) (hl : 10612 ≤ b) (hh : b < 10626) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10612 ∨ b = 10613 ∨ b = 10614 ∨ b = 10615 ∨ b = 10616 ∨ b = 10617 ∨ b = 10618 ∨ b = 10619 ∨ b = 10620 ∨ b = 10621 ∨ b = 10622 ∨ b = 10623 ∨ b = 10624 ∨ b = 10625 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10612
  · exact block_10613
  · exact block_10614
  · exact block_10615
  · exact block_10616
  · exact block_10617
  · exact block_10618
  · exact block_10619
  · exact block_10620
  · exact block_10621
  · exact block_10622
  · exact block_10623
  · exact block_10624
  · exact block_10625

end BFAsymptotic.ExactNode.CachedNode22
