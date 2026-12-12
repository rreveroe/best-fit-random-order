import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_90 : block 90 = true := by decide +kernel
private theorem block_91 : block 91 = true := by decide +kernel
private theorem block_92 : block 92 = true := by decide +kernel
private theorem block_93 : block 93 = true := by decide +kernel
private theorem block_94 : block 94 = true := by decide +kernel
private theorem block_95 : block 95 = true := by decide +kernel
private theorem block_96 : block 96 = true := by decide +kernel
private theorem block_97 : block 97 = true := by decide +kernel
private theorem block_98 : block 98 = true := by decide +kernel
private theorem block_99 : block 99 = true := by decide +kernel

theorem checked_S009 (b : ℕ) (hl : 90 ≤ b) (hh : b < 100) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 90 ∨ b = 91 ∨ b = 92 ∨ b = 93 ∨ b = 94 ∨ b = 95 ∨ b = 96 ∨ b = 97 ∨ b = 98 ∨ b = 99 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_90
  · exact block_91
  · exact block_92
  · exact block_93
  · exact block_94
  · exact block_95
  · exact block_96
  · exact block_97
  · exact block_98
  · exact block_99

end BFAsymptotic.ExactNode.CachedNode11
