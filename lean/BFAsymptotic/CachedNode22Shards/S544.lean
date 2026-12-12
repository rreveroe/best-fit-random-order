import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7616 : block 7616 = true := by decide +kernel
private theorem block_7617 : block 7617 = true := by decide +kernel
private theorem block_7618 : block 7618 = true := by decide +kernel
private theorem block_7619 : block 7619 = true := by decide +kernel
private theorem block_7620 : block 7620 = true := by decide +kernel
private theorem block_7621 : block 7621 = true := by decide +kernel
private theorem block_7622 : block 7622 = true := by decide +kernel
private theorem block_7623 : block 7623 = true := by decide +kernel
private theorem block_7624 : block 7624 = true := by decide +kernel
private theorem block_7625 : block 7625 = true := by decide +kernel
private theorem block_7626 : block 7626 = true := by decide +kernel
private theorem block_7627 : block 7627 = true := by decide +kernel
private theorem block_7628 : block 7628 = true := by decide +kernel
private theorem block_7629 : block 7629 = true := by decide +kernel

theorem checked_S544 (b : ℕ) (hl : 7616 ≤ b) (hh : b < 7630) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7616 ∨ b = 7617 ∨ b = 7618 ∨ b = 7619 ∨ b = 7620 ∨ b = 7621 ∨ b = 7622 ∨ b = 7623 ∨ b = 7624 ∨ b = 7625 ∨ b = 7626 ∨ b = 7627 ∨ b = 7628 ∨ b = 7629 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7616
  · exact block_7617
  · exact block_7618
  · exact block_7619
  · exact block_7620
  · exact block_7621
  · exact block_7622
  · exact block_7623
  · exact block_7624
  · exact block_7625
  · exact block_7626
  · exact block_7627
  · exact block_7628
  · exact block_7629

end BFAsymptotic.ExactNode.CachedNode22
