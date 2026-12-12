import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4676 : block 4676 = true := by decide +kernel
private theorem block_4677 : block 4677 = true := by decide +kernel
private theorem block_4678 : block 4678 = true := by decide +kernel
private theorem block_4679 : block 4679 = true := by decide +kernel
private theorem block_4680 : block 4680 = true := by decide +kernel
private theorem block_4681 : block 4681 = true := by decide +kernel
private theorem block_4682 : block 4682 = true := by decide +kernel
private theorem block_4683 : block 4683 = true := by decide +kernel
private theorem block_4684 : block 4684 = true := by decide +kernel
private theorem block_4685 : block 4685 = true := by decide +kernel
private theorem block_4686 : block 4686 = true := by decide +kernel
private theorem block_4687 : block 4687 = true := by decide +kernel
private theorem block_4688 : block 4688 = true := by decide +kernel
private theorem block_4689 : block 4689 = true := by decide +kernel

theorem checked_S334 (b : ℕ) (hl : 4676 ≤ b) (hh : b < 4690) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4676 ∨ b = 4677 ∨ b = 4678 ∨ b = 4679 ∨ b = 4680 ∨ b = 4681 ∨ b = 4682 ∨ b = 4683 ∨ b = 4684 ∨ b = 4685 ∨ b = 4686 ∨ b = 4687 ∨ b = 4688 ∨ b = 4689 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4676
  · exact block_4677
  · exact block_4678
  · exact block_4679
  · exact block_4680
  · exact block_4681
  · exact block_4682
  · exact block_4683
  · exact block_4684
  · exact block_4685
  · exact block_4686
  · exact block_4687
  · exact block_4688
  · exact block_4689

end BFAsymptotic.ExactNode.CachedNode22
