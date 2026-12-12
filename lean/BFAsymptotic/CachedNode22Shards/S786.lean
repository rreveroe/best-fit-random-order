import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11004 : block 11004 = true := by decide +kernel
private theorem block_11005 : block 11005 = true := by decide +kernel
private theorem block_11006 : block 11006 = true := by decide +kernel
private theorem block_11007 : block 11007 = true := by decide +kernel
private theorem block_11008 : block 11008 = true := by decide +kernel
private theorem block_11009 : block 11009 = true := by decide +kernel
private theorem block_11010 : block 11010 = true := by decide +kernel
private theorem block_11011 : block 11011 = true := by decide +kernel
private theorem block_11012 : block 11012 = true := by decide +kernel
private theorem block_11013 : block 11013 = true := by decide +kernel
private theorem block_11014 : block 11014 = true := by decide +kernel
private theorem block_11015 : block 11015 = true := by decide +kernel
private theorem block_11016 : block 11016 = true := by decide +kernel
private theorem block_11017 : block 11017 = true := by decide +kernel

theorem checked_S786 (b : ℕ) (hl : 11004 ≤ b) (hh : b < 11018) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11004 ∨ b = 11005 ∨ b = 11006 ∨ b = 11007 ∨ b = 11008 ∨ b = 11009 ∨ b = 11010 ∨ b = 11011 ∨ b = 11012 ∨ b = 11013 ∨ b = 11014 ∨ b = 11015 ∨ b = 11016 ∨ b = 11017 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11004
  · exact block_11005
  · exact block_11006
  · exact block_11007
  · exact block_11008
  · exact block_11009
  · exact block_11010
  · exact block_11011
  · exact block_11012
  · exact block_11013
  · exact block_11014
  · exact block_11015
  · exact block_11016
  · exact block_11017

end BFAsymptotic.ExactNode.CachedNode22
