import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9100 : block 9100 = true := by decide +kernel
private theorem block_9101 : block 9101 = true := by decide +kernel
private theorem block_9102 : block 9102 = true := by decide +kernel
private theorem block_9103 : block 9103 = true := by decide +kernel
private theorem block_9104 : block 9104 = true := by decide +kernel
private theorem block_9105 : block 9105 = true := by decide +kernel
private theorem block_9106 : block 9106 = true := by decide +kernel
private theorem block_9107 : block 9107 = true := by decide +kernel
private theorem block_9108 : block 9108 = true := by decide +kernel
private theorem block_9109 : block 9109 = true := by decide +kernel
private theorem block_9110 : block 9110 = true := by decide +kernel
private theorem block_9111 : block 9111 = true := by decide +kernel
private theorem block_9112 : block 9112 = true := by decide +kernel
private theorem block_9113 : block 9113 = true := by decide +kernel

theorem checked_S650 (b : ℕ) (hl : 9100 ≤ b) (hh : b < 9114) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9100 ∨ b = 9101 ∨ b = 9102 ∨ b = 9103 ∨ b = 9104 ∨ b = 9105 ∨ b = 9106 ∨ b = 9107 ∨ b = 9108 ∨ b = 9109 ∨ b = 9110 ∨ b = 9111 ∨ b = 9112 ∨ b = 9113 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9100
  · exact block_9101
  · exact block_9102
  · exact block_9103
  · exact block_9104
  · exact block_9105
  · exact block_9106
  · exact block_9107
  · exact block_9108
  · exact block_9109
  · exact block_9110
  · exact block_9111
  · exact block_9112
  · exact block_9113

end BFAsymptotic.ExactNode.CachedNode22
