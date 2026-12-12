import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4802 : block 4802 = true := by decide +kernel
private theorem block_4803 : block 4803 = true := by decide +kernel
private theorem block_4804 : block 4804 = true := by decide +kernel
private theorem block_4805 : block 4805 = true := by decide +kernel
private theorem block_4806 : block 4806 = true := by decide +kernel
private theorem block_4807 : block 4807 = true := by decide +kernel
private theorem block_4808 : block 4808 = true := by decide +kernel
private theorem block_4809 : block 4809 = true := by decide +kernel
private theorem block_4810 : block 4810 = true := by decide +kernel
private theorem block_4811 : block 4811 = true := by decide +kernel
private theorem block_4812 : block 4812 = true := by decide +kernel
private theorem block_4813 : block 4813 = true := by decide +kernel
private theorem block_4814 : block 4814 = true := by decide +kernel
private theorem block_4815 : block 4815 = true := by decide +kernel

theorem checked_S343 (b : ℕ) (hl : 4802 ≤ b) (hh : b < 4816) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4802 ∨ b = 4803 ∨ b = 4804 ∨ b = 4805 ∨ b = 4806 ∨ b = 4807 ∨ b = 4808 ∨ b = 4809 ∨ b = 4810 ∨ b = 4811 ∨ b = 4812 ∨ b = 4813 ∨ b = 4814 ∨ b = 4815 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4802
  · exact block_4803
  · exact block_4804
  · exact block_4805
  · exact block_4806
  · exact block_4807
  · exact block_4808
  · exact block_4809
  · exact block_4810
  · exact block_4811
  · exact block_4812
  · exact block_4813
  · exact block_4814
  · exact block_4815

end BFAsymptotic.ExactNode.CachedNode22
