import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_80 : block 80 = true := by decide +kernel
private theorem block_81 : block 81 = true := by decide +kernel
private theorem block_82 : block 82 = true := by decide +kernel
private theorem block_83 : block 83 = true := by decide +kernel
private theorem block_84 : block 84 = true := by decide +kernel
private theorem block_85 : block 85 = true := by decide +kernel
private theorem block_86 : block 86 = true := by decide +kernel
private theorem block_87 : block 87 = true := by decide +kernel
private theorem block_88 : block 88 = true := by decide +kernel
private theorem block_89 : block 89 = true := by decide +kernel

theorem checked_S008 (b : ℕ) (hl : 80 ≤ b) (hh : b < 90) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 80 ∨ b = 81 ∨ b = 82 ∨ b = 83 ∨ b = 84 ∨ b = 85 ∨ b = 86 ∨ b = 87 ∨ b = 88 ∨ b = 89 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_80
  · exact block_81
  · exact block_82
  · exact block_83
  · exact block_84
  · exact block_85
  · exact block_86
  · exact block_87
  · exact block_88
  · exact block_89

end BFAsymptotic.ExactNode.CachedNode11
