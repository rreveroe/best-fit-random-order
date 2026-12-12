import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6608 : block 6608 = true := by decide +kernel
private theorem block_6609 : block 6609 = true := by decide +kernel
private theorem block_6610 : block 6610 = true := by decide +kernel
private theorem block_6611 : block 6611 = true := by decide +kernel
private theorem block_6612 : block 6612 = true := by decide +kernel
private theorem block_6613 : block 6613 = true := by decide +kernel
private theorem block_6614 : block 6614 = true := by decide +kernel
private theorem block_6615 : block 6615 = true := by decide +kernel
private theorem block_6616 : block 6616 = true := by decide +kernel
private theorem block_6617 : block 6617 = true := by decide +kernel
private theorem block_6618 : block 6618 = true := by decide +kernel
private theorem block_6619 : block 6619 = true := by decide +kernel
private theorem block_6620 : block 6620 = true := by decide +kernel
private theorem block_6621 : block 6621 = true := by decide +kernel

theorem checked_S472 (b : ℕ) (hl : 6608 ≤ b) (hh : b < 6622) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6608 ∨ b = 6609 ∨ b = 6610 ∨ b = 6611 ∨ b = 6612 ∨ b = 6613 ∨ b = 6614 ∨ b = 6615 ∨ b = 6616 ∨ b = 6617 ∨ b = 6618 ∨ b = 6619 ∨ b = 6620 ∨ b = 6621 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6608
  · exact block_6609
  · exact block_6610
  · exact block_6611
  · exact block_6612
  · exact block_6613
  · exact block_6614
  · exact block_6615
  · exact block_6616
  · exact block_6617
  · exact block_6618
  · exact block_6619
  · exact block_6620
  · exact block_6621

end BFAsymptotic.ExactNode.CachedNode22
