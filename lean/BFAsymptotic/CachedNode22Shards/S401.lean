import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5614 : block 5614 = true := by decide +kernel
private theorem block_5615 : block 5615 = true := by decide +kernel
private theorem block_5616 : block 5616 = true := by decide +kernel
private theorem block_5617 : block 5617 = true := by decide +kernel
private theorem block_5618 : block 5618 = true := by decide +kernel
private theorem block_5619 : block 5619 = true := by decide +kernel
private theorem block_5620 : block 5620 = true := by decide +kernel
private theorem block_5621 : block 5621 = true := by decide +kernel
private theorem block_5622 : block 5622 = true := by decide +kernel
private theorem block_5623 : block 5623 = true := by decide +kernel
private theorem block_5624 : block 5624 = true := by decide +kernel
private theorem block_5625 : block 5625 = true := by decide +kernel
private theorem block_5626 : block 5626 = true := by decide +kernel
private theorem block_5627 : block 5627 = true := by decide +kernel

theorem checked_S401 (b : ℕ) (hl : 5614 ≤ b) (hh : b < 5628) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5614 ∨ b = 5615 ∨ b = 5616 ∨ b = 5617 ∨ b = 5618 ∨ b = 5619 ∨ b = 5620 ∨ b = 5621 ∨ b = 5622 ∨ b = 5623 ∨ b = 5624 ∨ b = 5625 ∨ b = 5626 ∨ b = 5627 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5614
  · exact block_5615
  · exact block_5616
  · exact block_5617
  · exact block_5618
  · exact block_5619
  · exact block_5620
  · exact block_5621
  · exact block_5622
  · exact block_5623
  · exact block_5624
  · exact block_5625
  · exact block_5626
  · exact block_5627

end BFAsymptotic.ExactNode.CachedNode22
