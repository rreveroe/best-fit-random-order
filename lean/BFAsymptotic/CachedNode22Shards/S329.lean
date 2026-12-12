import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4606 : block 4606 = true := by decide +kernel
private theorem block_4607 : block 4607 = true := by decide +kernel
private theorem block_4608 : block 4608 = true := by decide +kernel
private theorem block_4609 : block 4609 = true := by decide +kernel
private theorem block_4610 : block 4610 = true := by decide +kernel
private theorem block_4611 : block 4611 = true := by decide +kernel
private theorem block_4612 : block 4612 = true := by decide +kernel
private theorem block_4613 : block 4613 = true := by decide +kernel
private theorem block_4614 : block 4614 = true := by decide +kernel
private theorem block_4615 : block 4615 = true := by decide +kernel
private theorem block_4616 : block 4616 = true := by decide +kernel
private theorem block_4617 : block 4617 = true := by decide +kernel
private theorem block_4618 : block 4618 = true := by decide +kernel
private theorem block_4619 : block 4619 = true := by decide +kernel

theorem checked_S329 (b : ℕ) (hl : 4606 ≤ b) (hh : b < 4620) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4606 ∨ b = 4607 ∨ b = 4608 ∨ b = 4609 ∨ b = 4610 ∨ b = 4611 ∨ b = 4612 ∨ b = 4613 ∨ b = 4614 ∨ b = 4615 ∨ b = 4616 ∨ b = 4617 ∨ b = 4618 ∨ b = 4619 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4606
  · exact block_4607
  · exact block_4608
  · exact block_4609
  · exact block_4610
  · exact block_4611
  · exact block_4612
  · exact block_4613
  · exact block_4614
  · exact block_4615
  · exact block_4616
  · exact block_4617
  · exact block_4618
  · exact block_4619

end BFAsymptotic.ExactNode.CachedNode22
