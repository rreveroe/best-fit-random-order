import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_72 : block 72 = true := by decide +kernel
private theorem block_73 : block 73 = true := by decide +kernel
private theorem block_74 : block 74 = true := by decide +kernel
private theorem block_75 : block 75 = true := by decide +kernel
private theorem block_76 : block 76 = true := by decide +kernel
private theorem block_77 : block 77 = true := by decide +kernel
private theorem block_78 : block 78 = true := by decide +kernel
private theorem block_79 : block 79 = true := by decide +kernel
private theorem block_80 : block 80 = true := by decide +kernel

theorem checked_S008 (b : ℕ) (hl : 72 ≤ b) (hh : b < 81) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 72 ∨ b = 73 ∨ b = 74 ∨ b = 75 ∨ b = 76 ∨ b = 77 ∨ b = 78 ∨ b = 79 ∨ b = 80 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_72
  · exact block_73
  · exact block_74
  · exact block_75
  · exact block_76
  · exact block_77
  · exact block_78
  · exact block_79
  · exact block_80

end BFAsymptotic.ExactNode.CachedNode16
