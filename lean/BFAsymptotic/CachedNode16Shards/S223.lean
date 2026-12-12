import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2007 : block 2007 = true := by decide +kernel
private theorem block_2008 : block 2008 = true := by decide +kernel
private theorem block_2009 : block 2009 = true := by decide +kernel
private theorem block_2010 : block 2010 = true := by decide +kernel
private theorem block_2011 : block 2011 = true := by decide +kernel
private theorem block_2012 : block 2012 = true := by decide +kernel
private theorem block_2013 : block 2013 = true := by decide +kernel
private theorem block_2014 : block 2014 = true := by decide +kernel
private theorem block_2015 : block 2015 = true := by decide +kernel

theorem checked_S223 (b : ℕ) (hl : 2007 ≤ b) (hh : b < 2016) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2007 ∨ b = 2008 ∨ b = 2009 ∨ b = 2010 ∨ b = 2011 ∨ b = 2012 ∨ b = 2013 ∨ b = 2014 ∨ b = 2015 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2007
  · exact block_2008
  · exact block_2009
  · exact block_2010
  · exact block_2011
  · exact block_2012
  · exact block_2013
  · exact block_2014
  · exact block_2015

end BFAsymptotic.ExactNode.CachedNode16
