import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_27 : block 27 = true := by decide +kernel
private theorem block_28 : block 28 = true := by decide +kernel
private theorem block_29 : block 29 = true := by decide +kernel
private theorem block_30 : block 30 = true := by decide +kernel
private theorem block_31 : block 31 = true := by decide +kernel
private theorem block_32 : block 32 = true := by decide +kernel
private theorem block_33 : block 33 = true := by decide +kernel
private theorem block_34 : block 34 = true := by decide +kernel
private theorem block_35 : block 35 = true := by decide +kernel

theorem checked_S003 (b : ℕ) (hl : 27 ≤ b) (hh : b < 36) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 ∨ b = 32 ∨ b = 33 ∨ b = 34 ∨ b = 35 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35

end BFAsymptotic.ExactNode.CachedNode16
