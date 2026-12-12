import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_88 : block 88 = true := by decide +kernel
private theorem block_89 : block 89 = true := by decide +kernel
private theorem block_90 : block 90 = true := by decide +kernel
private theorem block_91 : block 91 = true := by decide +kernel
private theorem block_92 : block 92 = true := by decide +kernel
private theorem block_93 : block 93 = true := by decide +kernel
private theorem block_94 : block 94 = true := by decide +kernel
private theorem block_95 : block 95 = true := by decide +kernel

theorem checked_S011 (b : ℕ) (hl : 88 ≤ b) (hh : b < 96) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 88 ∨ b = 89 ∨ b = 90 ∨ b = 91 ∨ b = 92 ∨ b = 93 ∨ b = 94 ∨ b = 95 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_88
  · exact block_89
  · exact block_90
  · exact block_91
  · exact block_92
  · exact block_93
  · exact block_94
  · exact block_95

end BFAsymptotic.ExactNode.CachedNode10
