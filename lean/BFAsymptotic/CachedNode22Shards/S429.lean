import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6006 : block 6006 = true := by decide +kernel
private theorem block_6007 : block 6007 = true := by decide +kernel
private theorem block_6008 : block 6008 = true := by decide +kernel
private theorem block_6009 : block 6009 = true := by decide +kernel
private theorem block_6010 : block 6010 = true := by decide +kernel
private theorem block_6011 : block 6011 = true := by decide +kernel
private theorem block_6012 : block 6012 = true := by decide +kernel
private theorem block_6013 : block 6013 = true := by decide +kernel
private theorem block_6014 : block 6014 = true := by decide +kernel
private theorem block_6015 : block 6015 = true := by decide +kernel
private theorem block_6016 : block 6016 = true := by decide +kernel
private theorem block_6017 : block 6017 = true := by decide +kernel
private theorem block_6018 : block 6018 = true := by decide +kernel
private theorem block_6019 : block 6019 = true := by decide +kernel

theorem checked_S429 (b : ℕ) (hl : 6006 ≤ b) (hh : b < 6020) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6006 ∨ b = 6007 ∨ b = 6008 ∨ b = 6009 ∨ b = 6010 ∨ b = 6011 ∨ b = 6012 ∨ b = 6013 ∨ b = 6014 ∨ b = 6015 ∨ b = 6016 ∨ b = 6017 ∨ b = 6018 ∨ b = 6019 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6006
  · exact block_6007
  · exact block_6008
  · exact block_6009
  · exact block_6010
  · exact block_6011
  · exact block_6012
  · exact block_6013
  · exact block_6014
  · exact block_6015
  · exact block_6016
  · exact block_6017
  · exact block_6018
  · exact block_6019

end BFAsymptotic.ExactNode.CachedNode22
