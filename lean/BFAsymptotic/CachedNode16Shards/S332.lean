import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2988 : block 2988 = true := by decide +kernel
private theorem block_2989 : block 2989 = true := by decide +kernel
private theorem block_2990 : block 2990 = true := by decide +kernel
private theorem block_2991 : block 2991 = true := by decide +kernel
private theorem block_2992 : block 2992 = true := by decide +kernel
private theorem block_2993 : block 2993 = true := by decide +kernel
private theorem block_2994 : block 2994 = true := by decide +kernel
private theorem block_2995 : block 2995 = true := by decide +kernel
private theorem block_2996 : block 2996 = true := by decide +kernel

theorem checked_S332 (b : ℕ) (hl : 2988 ≤ b) (hh : b < 2997) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2988 ∨ b = 2989 ∨ b = 2990 ∨ b = 2991 ∨ b = 2992 ∨ b = 2993 ∨ b = 2994 ∨ b = 2995 ∨ b = 2996 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2988
  · exact block_2989
  · exact block_2990
  · exact block_2991
  · exact block_2992
  · exact block_2993
  · exact block_2994
  · exact block_2995
  · exact block_2996

end BFAsymptotic.ExactNode.CachedNode16
