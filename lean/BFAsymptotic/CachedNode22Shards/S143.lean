import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_2009 : block 2009 = true := by decide +kernel
private theorem block_2010 : block 2010 = true := by decide +kernel
private theorem block_2011 : block 2011 = true := by decide +kernel
private theorem block_2012 : block 2012 = true := by decide +kernel
private theorem block_2013 : block 2013 = true := by decide +kernel
private theorem block_2014 : block 2014 = true := by decide +kernel
private theorem block_2015 : block 2015 = true := by decide +kernel

theorem checked_S143 (b : ℕ) (hl : 2002 ≤ b) (hh : b < 2016) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2002 ∨ b = 2003 ∨ b = 2004 ∨ b = 2005 ∨ b = 2006 ∨ b = 2007 ∨ b = 2008 ∨ b = 2009 ∨ b = 2010 ∨ b = 2011 ∨ b = 2012 ∨ b = 2013 ∨ b = 2014 ∨ b = 2015 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2002
  · exact block_2003
  · exact block_2004
  · exact block_2005
  · exact block_2006
  · exact block_2007
  · exact block_2008
  · exact block_2009
  · exact block_2010
  · exact block_2011
  · exact block_2012
  · exact block_2013
  · exact block_2014
  · exact block_2015

end BFAsymptotic.ExactNode.CachedNode22
