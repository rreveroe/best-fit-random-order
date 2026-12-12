import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_108 : block 108 = true := by decide +kernel
private theorem block_109 : block 109 = true := by decide +kernel
private theorem block_110 : block 110 = true := by decide +kernel
private theorem block_111 : block 111 = true := by decide +kernel
private theorem block_112 : block 112 = true := by decide +kernel
private theorem block_113 : block 113 = true := by decide +kernel
private theorem block_114 : block 114 = true := by decide +kernel
private theorem block_115 : block 115 = true := by decide +kernel
private theorem block_116 : block 116 = true := by decide +kernel

theorem checked_S012 (b : ℕ) (hl : 108 ≤ b) (hh : b < 117) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 108 ∨ b = 109 ∨ b = 110 ∨ b = 111 ∨ b = 112 ∨ b = 113 ∨ b = 114 ∨ b = 115 ∨ b = 116 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_108
  · exact block_109
  · exact block_110
  · exact block_111
  · exact block_112
  · exact block_113
  · exact block_114
  · exact block_115
  · exact block_116

end BFAsymptotic.ExactNode.CachedNode16
