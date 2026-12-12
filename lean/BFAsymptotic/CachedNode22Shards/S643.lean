import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9002 : block 9002 = true := by decide +kernel
private theorem block_9003 : block 9003 = true := by decide +kernel
private theorem block_9004 : block 9004 = true := by decide +kernel
private theorem block_9005 : block 9005 = true := by decide +kernel
private theorem block_9006 : block 9006 = true := by decide +kernel
private theorem block_9007 : block 9007 = true := by decide +kernel
private theorem block_9008 : block 9008 = true := by decide +kernel
private theorem block_9009 : block 9009 = true := by decide +kernel
private theorem block_9010 : block 9010 = true := by decide +kernel
private theorem block_9011 : block 9011 = true := by decide +kernel
private theorem block_9012 : block 9012 = true := by decide +kernel
private theorem block_9013 : block 9013 = true := by decide +kernel
private theorem block_9014 : block 9014 = true := by decide +kernel
private theorem block_9015 : block 9015 = true := by decide +kernel

theorem checked_S643 (b : ℕ) (hl : 9002 ≤ b) (hh : b < 9016) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9002 ∨ b = 9003 ∨ b = 9004 ∨ b = 9005 ∨ b = 9006 ∨ b = 9007 ∨ b = 9008 ∨ b = 9009 ∨ b = 9010 ∨ b = 9011 ∨ b = 9012 ∨ b = 9013 ∨ b = 9014 ∨ b = 9015 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9002
  · exact block_9003
  · exact block_9004
  · exact block_9005
  · exact block_9006
  · exact block_9007
  · exact block_9008
  · exact block_9009
  · exact block_9010
  · exact block_9011
  · exact block_9012
  · exact block_9013
  · exact block_9014
  · exact block_9015

end BFAsymptotic.ExactNode.CachedNode22
