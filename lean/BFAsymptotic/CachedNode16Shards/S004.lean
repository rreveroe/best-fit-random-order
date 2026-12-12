import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_36 : block 36 = true := by decide +kernel
private theorem block_37 : block 37 = true := by decide +kernel
private theorem block_38 : block 38 = true := by decide +kernel
private theorem block_39 : block 39 = true := by decide +kernel
private theorem block_40 : block 40 = true := by decide +kernel
private theorem block_41 : block 41 = true := by decide +kernel
private theorem block_42 : block 42 = true := by decide +kernel
private theorem block_43 : block 43 = true := by decide +kernel
private theorem block_44 : block 44 = true := by decide +kernel

theorem checked_S004 (b : ℕ) (hl : 36 ≤ b) (hh : b < 45) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 36 ∨ b = 37 ∨ b = 38 ∨ b = 39 ∨ b = 40 ∨ b = 41 ∨ b = 42 ∨ b = 43 ∨ b = 44 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44

end BFAsymptotic.ExactNode.CachedNode16
