import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9870 : block 9870 = true := by decide +kernel
private theorem block_9871 : block 9871 = true := by decide +kernel
private theorem block_9872 : block 9872 = true := by decide +kernel
private theorem block_9873 : block 9873 = true := by decide +kernel
private theorem block_9874 : block 9874 = true := by decide +kernel
private theorem block_9875 : block 9875 = true := by decide +kernel
private theorem block_9876 : block 9876 = true := by decide +kernel
private theorem block_9877 : block 9877 = true := by decide +kernel
private theorem block_9878 : block 9878 = true := by decide +kernel
private theorem block_9879 : block 9879 = true := by decide +kernel
private theorem block_9880 : block 9880 = true := by decide +kernel
private theorem block_9881 : block 9881 = true := by decide +kernel
private theorem block_9882 : block 9882 = true := by decide +kernel
private theorem block_9883 : block 9883 = true := by decide +kernel

theorem checked_S705 (b : ℕ) (hl : 9870 ≤ b) (hh : b < 9884) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9870 ∨ b = 9871 ∨ b = 9872 ∨ b = 9873 ∨ b = 9874 ∨ b = 9875 ∨ b = 9876 ∨ b = 9877 ∨ b = 9878 ∨ b = 9879 ∨ b = 9880 ∨ b = 9881 ∨ b = 9882 ∨ b = 9883 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9870
  · exact block_9871
  · exact block_9872
  · exact block_9873
  · exact block_9874
  · exact block_9875
  · exact block_9876
  · exact block_9877
  · exact block_9878
  · exact block_9879
  · exact block_9880
  · exact block_9881
  · exact block_9882
  · exact block_9883

end BFAsymptotic.ExactNode.CachedNode22
