import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3987 : block 3987 = true := by decide +kernel
private theorem block_3988 : block 3988 = true := by decide +kernel
private theorem block_3989 : block 3989 = true := by decide +kernel
private theorem block_3990 : block 3990 = true := by decide +kernel
private theorem block_3991 : block 3991 = true := by decide +kernel
private theorem block_3992 : block 3992 = true := by decide +kernel
private theorem block_3993 : block 3993 = true := by decide +kernel
private theorem block_3994 : block 3994 = true := by decide +kernel
private theorem block_3995 : block 3995 = true := by decide +kernel

theorem checked_S443 (b : ℕ) (hl : 3987 ≤ b) (hh : b < 3996) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3987 ∨ b = 3988 ∨ b = 3989 ∨ b = 3990 ∨ b = 3991 ∨ b = 3992 ∨ b = 3993 ∨ b = 3994 ∨ b = 3995 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3987
  · exact block_3988
  · exact block_3989
  · exact block_3990
  · exact block_3991
  · exact block_3992
  · exact block_3993
  · exact block_3994
  · exact block_3995

end BFAsymptotic.ExactNode.CachedNode16
