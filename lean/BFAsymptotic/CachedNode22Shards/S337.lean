import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4718 : block 4718 = true := by decide +kernel
private theorem block_4719 : block 4719 = true := by decide +kernel
private theorem block_4720 : block 4720 = true := by decide +kernel
private theorem block_4721 : block 4721 = true := by decide +kernel
private theorem block_4722 : block 4722 = true := by decide +kernel
private theorem block_4723 : block 4723 = true := by decide +kernel
private theorem block_4724 : block 4724 = true := by decide +kernel
private theorem block_4725 : block 4725 = true := by decide +kernel
private theorem block_4726 : block 4726 = true := by decide +kernel
private theorem block_4727 : block 4727 = true := by decide +kernel
private theorem block_4728 : block 4728 = true := by decide +kernel
private theorem block_4729 : block 4729 = true := by decide +kernel
private theorem block_4730 : block 4730 = true := by decide +kernel
private theorem block_4731 : block 4731 = true := by decide +kernel

theorem checked_S337 (b : ℕ) (hl : 4718 ≤ b) (hh : b < 4732) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4718 ∨ b = 4719 ∨ b = 4720 ∨ b = 4721 ∨ b = 4722 ∨ b = 4723 ∨ b = 4724 ∨ b = 4725 ∨ b = 4726 ∨ b = 4727 ∨ b = 4728 ∨ b = 4729 ∨ b = 4730 ∨ b = 4731 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4718
  · exact block_4719
  · exact block_4720
  · exact block_4721
  · exact block_4722
  · exact block_4723
  · exact block_4724
  · exact block_4725
  · exact block_4726
  · exact block_4727
  · exact block_4728
  · exact block_4729
  · exact block_4730
  · exact block_4731

end BFAsymptotic.ExactNode.CachedNode22
