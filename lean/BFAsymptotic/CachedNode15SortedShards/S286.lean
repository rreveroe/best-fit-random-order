import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2002 : block 2002 = true := by decide +kernel
private theorem block_2003 : block 2003 = true := by decide +kernel
private theorem block_2004 : block 2004 = true := by decide +kernel
private theorem block_2005 : block 2005 = true := by decide +kernel
private theorem block_2006 : block 2006 = true := by decide +kernel
private theorem block_2007 : block 2007 = true := by decide +kernel
private theorem block_2008 : block 2008 = true := by decide +kernel

theorem checked_S286 (b : ℕ) (hl : 2002 ≤ b) (hh : b < 2009) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2002 ∨ b = 2003 ∨ b = 2004 ∨ b = 2005 ∨ b = 2006 ∨ b = 2007 ∨ b = 2008 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2002
  · exact block_2003
  · exact block_2004
  · exact block_2005
  · exact block_2006
  · exact block_2007
  · exact block_2008

end BFAsymptotic.ExactNode.CachedNode15Sorted
