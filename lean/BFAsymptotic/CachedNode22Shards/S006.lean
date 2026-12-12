import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_84 : block 84 = true := by decide +kernel
private theorem block_85 : block 85 = true := by decide +kernel
private theorem block_86 : block 86 = true := by decide +kernel
private theorem block_87 : block 87 = true := by decide +kernel
private theorem block_88 : block 88 = true := by decide +kernel
private theorem block_89 : block 89 = true := by decide +kernel
private theorem block_90 : block 90 = true := by decide +kernel
private theorem block_91 : block 91 = true := by decide +kernel
private theorem block_92 : block 92 = true := by decide +kernel
private theorem block_93 : block 93 = true := by decide +kernel
private theorem block_94 : block 94 = true := by decide +kernel
private theorem block_95 : block 95 = true := by decide +kernel
private theorem block_96 : block 96 = true := by decide +kernel
private theorem block_97 : block 97 = true := by decide +kernel

theorem checked_S006 (b : ℕ) (hl : 84 ≤ b) (hh : b < 98) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 84 ∨ b = 85 ∨ b = 86 ∨ b = 87 ∨ b = 88 ∨ b = 89 ∨ b = 90 ∨ b = 91 ∨ b = 92 ∨ b = 93 ∨ b = 94 ∨ b = 95 ∨ b = 96 ∨ b = 97 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_84
  · exact block_85
  · exact block_86
  · exact block_87
  · exact block_88
  · exact block_89
  · exact block_90
  · exact block_91
  · exact block_92
  · exact block_93
  · exact block_94
  · exact block_95
  · exact block_96
  · exact block_97

end BFAsymptotic.ExactNode.CachedNode22
