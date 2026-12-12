import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3990 : block 3990 = true := by decide +kernel
private theorem block_3991 : block 3991 = true := by decide +kernel
private theorem block_3992 : block 3992 = true := by decide +kernel
private theorem block_3993 : block 3993 = true := by decide +kernel
private theorem block_3994 : block 3994 = true := by decide +kernel
private theorem block_3995 : block 3995 = true := by decide +kernel
private theorem block_3996 : block 3996 = true := by decide +kernel
private theorem block_3997 : block 3997 = true := by decide +kernel
private theorem block_3998 : block 3998 = true := by decide +kernel
private theorem block_3999 : block 3999 = true := by decide +kernel
private theorem block_4000 : block 4000 = true := by decide +kernel
private theorem block_4001 : block 4001 = true := by decide +kernel
private theorem block_4002 : block 4002 = true := by decide +kernel
private theorem block_4003 : block 4003 = true := by decide +kernel

theorem checked_S285 (b : ℕ) (hl : 3990 ≤ b) (hh : b < 4004) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3990 ∨ b = 3991 ∨ b = 3992 ∨ b = 3993 ∨ b = 3994 ∨ b = 3995 ∨ b = 3996 ∨ b = 3997 ∨ b = 3998 ∨ b = 3999 ∨ b = 4000 ∨ b = 4001 ∨ b = 4002 ∨ b = 4003 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3990
  · exact block_3991
  · exact block_3992
  · exact block_3993
  · exact block_3994
  · exact block_3995
  · exact block_3996
  · exact block_3997
  · exact block_3998
  · exact block_3999
  · exact block_4000
  · exact block_4001
  · exact block_4002
  · exact block_4003

end BFAsymptotic.ExactNode.CachedNode22
