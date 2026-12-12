import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_104 : block 104 = true := by decide +kernel
private theorem block_105 : block 105 = true := by decide +kernel
private theorem block_106 : block 106 = true := by decide +kernel
private theorem block_107 : block 107 = true := by decide +kernel
private theorem block_108 : block 108 = true := by decide +kernel
private theorem block_109 : block 109 = true := by decide +kernel
private theorem block_110 : block 110 = true := by decide +kernel
private theorem block_111 : block 111 = true := by decide +kernel

theorem checked_S013 (b : ℕ) (hl : 104 ≤ b) (hh : b < 112) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 104 ∨ b = 105 ∨ b = 106 ∨ b = 107 ∨ b = 108 ∨ b = 109 ∨ b = 110 ∨ b = 111 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_104
  · exact block_105
  · exact block_106
  · exact block_107
  · exact block_108
  · exact block_109
  · exact block_110
  · exact block_111

end BFAsymptotic.ExactNode.CachedNode10
