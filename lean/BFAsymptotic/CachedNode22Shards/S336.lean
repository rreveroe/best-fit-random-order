import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4704 : block 4704 = true := by decide +kernel
private theorem block_4705 : block 4705 = true := by decide +kernel
private theorem block_4706 : block 4706 = true := by decide +kernel
private theorem block_4707 : block 4707 = true := by decide +kernel
private theorem block_4708 : block 4708 = true := by decide +kernel
private theorem block_4709 : block 4709 = true := by decide +kernel
private theorem block_4710 : block 4710 = true := by decide +kernel
private theorem block_4711 : block 4711 = true := by decide +kernel
private theorem block_4712 : block 4712 = true := by decide +kernel
private theorem block_4713 : block 4713 = true := by decide +kernel
private theorem block_4714 : block 4714 = true := by decide +kernel
private theorem block_4715 : block 4715 = true := by decide +kernel
private theorem block_4716 : block 4716 = true := by decide +kernel
private theorem block_4717 : block 4717 = true := by decide +kernel

theorem checked_S336 (b : ℕ) (hl : 4704 ≤ b) (hh : b < 4718) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4704 ∨ b = 4705 ∨ b = 4706 ∨ b = 4707 ∨ b = 4708 ∨ b = 4709 ∨ b = 4710 ∨ b = 4711 ∨ b = 4712 ∨ b = 4713 ∨ b = 4714 ∨ b = 4715 ∨ b = 4716 ∨ b = 4717 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4704
  · exact block_4705
  · exact block_4706
  · exact block_4707
  · exact block_4708
  · exact block_4709
  · exact block_4710
  · exact block_4711
  · exact block_4712
  · exact block_4713
  · exact block_4714
  · exact block_4715
  · exact block_4716
  · exact block_4717

end BFAsymptotic.ExactNode.CachedNode22
