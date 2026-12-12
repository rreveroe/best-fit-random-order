import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_40 : block 40 = true := by decide +kernel
private theorem block_41 : block 41 = true := by decide +kernel
private theorem block_42 : block 42 = true := by decide +kernel
private theorem block_43 : block 43 = true := by decide +kernel
private theorem block_44 : block 44 = true := by decide +kernel
private theorem block_45 : block 45 = true := by decide +kernel
private theorem block_46 : block 46 = true := by decide +kernel
private theorem block_47 : block 47 = true := by decide +kernel
private theorem block_48 : block 48 = true := by decide +kernel
private theorem block_49 : block 49 = true := by decide +kernel

theorem checked_S004 (b : ℕ) (hl : 40 ≤ b) (hh : b < 50) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 40 ∨ b = 41 ∨ b = 42 ∨ b = 43 ∨ b = 44 ∨ b = 45 ∨ b = 46 ∨ b = 47 ∨ b = 48 ∨ b = 49 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48
  · exact block_49

end BFAsymptotic.ExactNode.CachedNode11
