import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5096 : block 5096 = true := by decide +kernel
private theorem block_5097 : block 5097 = true := by decide +kernel
private theorem block_5098 : block 5098 = true := by decide +kernel
private theorem block_5099 : block 5099 = true := by decide +kernel
private theorem block_5100 : block 5100 = true := by decide +kernel
private theorem block_5101 : block 5101 = true := by decide +kernel
private theorem block_5102 : block 5102 = true := by decide +kernel
private theorem block_5103 : block 5103 = true := by decide +kernel
private theorem block_5104 : block 5104 = true := by decide +kernel
private theorem block_5105 : block 5105 = true := by decide +kernel
private theorem block_5106 : block 5106 = true := by decide +kernel
private theorem block_5107 : block 5107 = true := by decide +kernel
private theorem block_5108 : block 5108 = true := by decide +kernel
private theorem block_5109 : block 5109 = true := by decide +kernel

theorem checked_S364 (b : ℕ) (hl : 5096 ≤ b) (hh : b < 5110) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5096 ∨ b = 5097 ∨ b = 5098 ∨ b = 5099 ∨ b = 5100 ∨ b = 5101 ∨ b = 5102 ∨ b = 5103 ∨ b = 5104 ∨ b = 5105 ∨ b = 5106 ∨ b = 5107 ∨ b = 5108 ∨ b = 5109 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5096
  · exact block_5097
  · exact block_5098
  · exact block_5099
  · exact block_5100
  · exact block_5101
  · exact block_5102
  · exact block_5103
  · exact block_5104
  · exact block_5105
  · exact block_5106
  · exact block_5107
  · exact block_5108
  · exact block_5109

end BFAsymptotic.ExactNode.CachedNode22
