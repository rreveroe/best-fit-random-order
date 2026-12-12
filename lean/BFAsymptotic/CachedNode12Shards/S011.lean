import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_110 : block 110 = true := by decide +kernel
private theorem block_111 : block 111 = true := by decide +kernel
private theorem block_112 : block 112 = true := by decide +kernel
private theorem block_113 : block 113 = true := by decide +kernel
private theorem block_114 : block 114 = true := by decide +kernel
private theorem block_115 : block 115 = true := by decide +kernel
private theorem block_116 : block 116 = true := by decide +kernel
private theorem block_117 : block 117 = true := by decide +kernel
private theorem block_118 : block 118 = true := by decide +kernel
private theorem block_119 : block 119 = true := by decide +kernel

theorem checked_S011 (b : ℕ) (hl : 110 ≤ b) (hh : b < 120) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 110 ∨ b = 111 ∨ b = 112 ∨ b = 113 ∨ b = 114 ∨ b = 115 ∨ b = 116 ∨ b = 117 ∨ b = 118 ∨ b = 119 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_110
  · exact block_111
  · exact block_112
  · exact block_113
  · exact block_114
  · exact block_115
  · exact block_116
  · exact block_117
  · exact block_118
  · exact block_119

end BFAsymptotic.ExactNode.CachedNode12
