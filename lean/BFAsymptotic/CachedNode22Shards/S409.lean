import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5726 : block 5726 = true := by decide +kernel
private theorem block_5727 : block 5727 = true := by decide +kernel
private theorem block_5728 : block 5728 = true := by decide +kernel
private theorem block_5729 : block 5729 = true := by decide +kernel
private theorem block_5730 : block 5730 = true := by decide +kernel
private theorem block_5731 : block 5731 = true := by decide +kernel
private theorem block_5732 : block 5732 = true := by decide +kernel
private theorem block_5733 : block 5733 = true := by decide +kernel
private theorem block_5734 : block 5734 = true := by decide +kernel
private theorem block_5735 : block 5735 = true := by decide +kernel
private theorem block_5736 : block 5736 = true := by decide +kernel
private theorem block_5737 : block 5737 = true := by decide +kernel
private theorem block_5738 : block 5738 = true := by decide +kernel
private theorem block_5739 : block 5739 = true := by decide +kernel

theorem checked_S409 (b : ℕ) (hl : 5726 ≤ b) (hh : b < 5740) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5726 ∨ b = 5727 ∨ b = 5728 ∨ b = 5729 ∨ b = 5730 ∨ b = 5731 ∨ b = 5732 ∨ b = 5733 ∨ b = 5734 ∨ b = 5735 ∨ b = 5736 ∨ b = 5737 ∨ b = 5738 ∨ b = 5739 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5726
  · exact block_5727
  · exact block_5728
  · exact block_5729
  · exact block_5730
  · exact block_5731
  · exact block_5732
  · exact block_5733
  · exact block_5734
  · exact block_5735
  · exact block_5736
  · exact block_5737
  · exact block_5738
  · exact block_5739

end BFAsymptotic.ExactNode.CachedNode22
