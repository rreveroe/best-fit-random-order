import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4004 : block 4004 = true := by decide +kernel
private theorem block_4005 : block 4005 = true := by decide +kernel
private theorem block_4006 : block 4006 = true := by decide +kernel
private theorem block_4007 : block 4007 = true := by decide +kernel
private theorem block_4008 : block 4008 = true := by decide +kernel
private theorem block_4009 : block 4009 = true := by decide +kernel
private theorem block_4010 : block 4010 = true := by decide +kernel
private theorem block_4011 : block 4011 = true := by decide +kernel
private theorem block_4012 : block 4012 = true := by decide +kernel
private theorem block_4013 : block 4013 = true := by decide +kernel
private theorem block_4014 : block 4014 = true := by decide +kernel
private theorem block_4015 : block 4015 = true := by decide +kernel
private theorem block_4016 : block 4016 = true := by decide +kernel
private theorem block_4017 : block 4017 = true := by decide +kernel

theorem checked_S286 (b : ℕ) (hl : 4004 ≤ b) (hh : b < 4018) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4004 ∨ b = 4005 ∨ b = 4006 ∨ b = 4007 ∨ b = 4008 ∨ b = 4009 ∨ b = 4010 ∨ b = 4011 ∨ b = 4012 ∨ b = 4013 ∨ b = 4014 ∨ b = 4015 ∨ b = 4016 ∨ b = 4017 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4004
  · exact block_4005
  · exact block_4006
  · exact block_4007
  · exact block_4008
  · exact block_4009
  · exact block_4010
  · exact block_4011
  · exact block_4012
  · exact block_4013
  · exact block_4014
  · exact block_4015
  · exact block_4016
  · exact block_4017

end BFAsymptotic.ExactNode.CachedNode22
