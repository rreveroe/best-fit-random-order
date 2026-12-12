import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9058 : block 9058 = true := by decide +kernel
private theorem block_9059 : block 9059 = true := by decide +kernel
private theorem block_9060 : block 9060 = true := by decide +kernel
private theorem block_9061 : block 9061 = true := by decide +kernel
private theorem block_9062 : block 9062 = true := by decide +kernel
private theorem block_9063 : block 9063 = true := by decide +kernel
private theorem block_9064 : block 9064 = true := by decide +kernel
private theorem block_9065 : block 9065 = true := by decide +kernel
private theorem block_9066 : block 9066 = true := by decide +kernel
private theorem block_9067 : block 9067 = true := by decide +kernel
private theorem block_9068 : block 9068 = true := by decide +kernel
private theorem block_9069 : block 9069 = true := by decide +kernel
private theorem block_9070 : block 9070 = true := by decide +kernel
private theorem block_9071 : block 9071 = true := by decide +kernel

theorem checked_S647 (b : ℕ) (hl : 9058 ≤ b) (hh : b < 9072) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9058 ∨ b = 9059 ∨ b = 9060 ∨ b = 9061 ∨ b = 9062 ∨ b = 9063 ∨ b = 9064 ∨ b = 9065 ∨ b = 9066 ∨ b = 9067 ∨ b = 9068 ∨ b = 9069 ∨ b = 9070 ∨ b = 9071 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9058
  · exact block_9059
  · exact block_9060
  · exact block_9061
  · exact block_9062
  · exact block_9063
  · exact block_9064
  · exact block_9065
  · exact block_9066
  · exact block_9067
  · exact block_9068
  · exact block_9069
  · exact block_9070
  · exact block_9071

end BFAsymptotic.ExactNode.CachedNode22
