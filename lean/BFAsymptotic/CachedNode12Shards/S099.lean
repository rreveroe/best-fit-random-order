import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_990 : block 990 = true := by decide +kernel
private theorem block_991 : block 991 = true := by decide +kernel
private theorem block_992 : block 992 = true := by decide +kernel
private theorem block_993 : block 993 = true := by decide +kernel
private theorem block_994 : block 994 = true := by decide +kernel
private theorem block_995 : block 995 = true := by decide +kernel
private theorem block_996 : block 996 = true := by decide +kernel
private theorem block_997 : block 997 = true := by decide +kernel
private theorem block_998 : block 998 = true := by decide +kernel
private theorem block_999 : block 999 = true := by decide +kernel

theorem checked_S099 (b : ℕ) (hl : 990 ≤ b) (hh : b < 1000) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 990 ∨ b = 991 ∨ b = 992 ∨ b = 993 ∨ b = 994 ∨ b = 995 ∨ b = 996 ∨ b = 997 ∨ b = 998 ∨ b = 999 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_990
  · exact block_991
  · exact block_992
  · exact block_993
  · exact block_994
  · exact block_995
  · exact block_996
  · exact block_997
  · exact block_998
  · exact block_999

end BFAsymptotic.ExactNode.CachedNode12
