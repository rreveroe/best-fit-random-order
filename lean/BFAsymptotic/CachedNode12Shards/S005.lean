import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_50 : block 50 = true := by decide +kernel
private theorem block_51 : block 51 = true := by decide +kernel
private theorem block_52 : block 52 = true := by decide +kernel
private theorem block_53 : block 53 = true := by decide +kernel
private theorem block_54 : block 54 = true := by decide +kernel
private theorem block_55 : block 55 = true := by decide +kernel
private theorem block_56 : block 56 = true := by decide +kernel
private theorem block_57 : block 57 = true := by decide +kernel
private theorem block_58 : block 58 = true := by decide +kernel
private theorem block_59 : block 59 = true := by decide +kernel

theorem checked_S005 (b : ℕ) (hl : 50 ≤ b) (hh : b < 60) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 50 ∨ b = 51 ∨ b = 52 ∨ b = 53 ∨ b = 54 ∨ b = 55 ∨ b = 56 ∨ b = 57 ∨ b = 58 ∨ b = 59 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_50
  · exact block_51
  · exact block_52
  · exact block_53
  · exact block_54
  · exact block_55
  · exact block_56
  · exact block_57
  · exact block_58
  · exact block_59

end BFAsymptotic.ExactNode.CachedNode12
