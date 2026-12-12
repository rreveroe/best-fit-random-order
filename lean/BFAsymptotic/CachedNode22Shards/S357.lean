import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4998 : block 4998 = true := by decide +kernel
private theorem block_4999 : block 4999 = true := by decide +kernel
private theorem block_5000 : block 5000 = true := by decide +kernel
private theorem block_5001 : block 5001 = true := by decide +kernel
private theorem block_5002 : block 5002 = true := by decide +kernel
private theorem block_5003 : block 5003 = true := by decide +kernel
private theorem block_5004 : block 5004 = true := by decide +kernel
private theorem block_5005 : block 5005 = true := by decide +kernel
private theorem block_5006 : block 5006 = true := by decide +kernel
private theorem block_5007 : block 5007 = true := by decide +kernel
private theorem block_5008 : block 5008 = true := by decide +kernel
private theorem block_5009 : block 5009 = true := by decide +kernel
private theorem block_5010 : block 5010 = true := by decide +kernel
private theorem block_5011 : block 5011 = true := by decide +kernel

theorem checked_S357 (b : ℕ) (hl : 4998 ≤ b) (hh : b < 5012) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4998 ∨ b = 4999 ∨ b = 5000 ∨ b = 5001 ∨ b = 5002 ∨ b = 5003 ∨ b = 5004 ∨ b = 5005 ∨ b = 5006 ∨ b = 5007 ∨ b = 5008 ∨ b = 5009 ∨ b = 5010 ∨ b = 5011 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4998
  · exact block_4999
  · exact block_5000
  · exact block_5001
  · exact block_5002
  · exact block_5003
  · exact block_5004
  · exact block_5005
  · exact block_5006
  · exact block_5007
  · exact block_5008
  · exact block_5009
  · exact block_5010
  · exact block_5011

end BFAsymptotic.ExactNode.CachedNode22
