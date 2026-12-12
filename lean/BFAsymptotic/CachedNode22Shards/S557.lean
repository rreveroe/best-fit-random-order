import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7798 : block 7798 = true := by decide +kernel
private theorem block_7799 : block 7799 = true := by decide +kernel
private theorem block_7800 : block 7800 = true := by decide +kernel
private theorem block_7801 : block 7801 = true := by decide +kernel
private theorem block_7802 : block 7802 = true := by decide +kernel
private theorem block_7803 : block 7803 = true := by decide +kernel
private theorem block_7804 : block 7804 = true := by decide +kernel
private theorem block_7805 : block 7805 = true := by decide +kernel
private theorem block_7806 : block 7806 = true := by decide +kernel
private theorem block_7807 : block 7807 = true := by decide +kernel
private theorem block_7808 : block 7808 = true := by decide +kernel
private theorem block_7809 : block 7809 = true := by decide +kernel
private theorem block_7810 : block 7810 = true := by decide +kernel
private theorem block_7811 : block 7811 = true := by decide +kernel

theorem checked_S557 (b : ℕ) (hl : 7798 ≤ b) (hh : b < 7812) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7798 ∨ b = 7799 ∨ b = 7800 ∨ b = 7801 ∨ b = 7802 ∨ b = 7803 ∨ b = 7804 ∨ b = 7805 ∨ b = 7806 ∨ b = 7807 ∨ b = 7808 ∨ b = 7809 ∨ b = 7810 ∨ b = 7811 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7798
  · exact block_7799
  · exact block_7800
  · exact block_7801
  · exact block_7802
  · exact block_7803
  · exact block_7804
  · exact block_7805
  · exact block_7806
  · exact block_7807
  · exact block_7808
  · exact block_7809
  · exact block_7810
  · exact block_7811

end BFAsymptotic.ExactNode.CachedNode22
