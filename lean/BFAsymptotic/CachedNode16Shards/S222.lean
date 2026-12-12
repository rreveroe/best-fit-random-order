import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1998 : block 1998 = true := by decide +kernel
private theorem block_1999 : block 1999 = true := by decide +kernel
private theorem block_2000 : block 2000 = true := by decide +kernel
private theorem block_2001 : block 2001 = true := by decide +kernel
private theorem block_2002 : block 2002 = true := by decide +kernel
private theorem block_2003 : block 2003 = true := by decide +kernel
private theorem block_2004 : block 2004 = true := by decide +kernel
private theorem block_2005 : block 2005 = true := by decide +kernel
private theorem block_2006 : block 2006 = true := by decide +kernel

theorem checked_S222 (b : ℕ) (hl : 1998 ≤ b) (hh : b < 2007) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1998 ∨ b = 1999 ∨ b = 2000 ∨ b = 2001 ∨ b = 2002 ∨ b = 2003 ∨ b = 2004 ∨ b = 2005 ∨ b = 2006 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1998
  · exact block_1999
  · exact block_2000
  · exact block_2001
  · exact block_2002
  · exact block_2003
  · exact block_2004
  · exact block_2005
  · exact block_2006

end BFAsymptotic.ExactNode.CachedNode16
