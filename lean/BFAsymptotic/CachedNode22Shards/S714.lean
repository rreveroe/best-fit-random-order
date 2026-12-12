import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9996 : block 9996 = true := by decide +kernel
private theorem block_9997 : block 9997 = true := by decide +kernel
private theorem block_9998 : block 9998 = true := by decide +kernel
private theorem block_9999 : block 9999 = true := by decide +kernel
private theorem block_10000 : block 10000 = true := by decide +kernel
private theorem block_10001 : block 10001 = true := by decide +kernel
private theorem block_10002 : block 10002 = true := by decide +kernel
private theorem block_10003 : block 10003 = true := by decide +kernel
private theorem block_10004 : block 10004 = true := by decide +kernel
private theorem block_10005 : block 10005 = true := by decide +kernel
private theorem block_10006 : block 10006 = true := by decide +kernel
private theorem block_10007 : block 10007 = true := by decide +kernel
private theorem block_10008 : block 10008 = true := by decide +kernel
private theorem block_10009 : block 10009 = true := by decide +kernel

theorem checked_S714 (b : ℕ) (hl : 9996 ≤ b) (hh : b < 10010) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9996 ∨ b = 9997 ∨ b = 9998 ∨ b = 9999 ∨ b = 10000 ∨ b = 10001 ∨ b = 10002 ∨ b = 10003 ∨ b = 10004 ∨ b = 10005 ∨ b = 10006 ∨ b = 10007 ∨ b = 10008 ∨ b = 10009 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9996
  · exact block_9997
  · exact block_9998
  · exact block_9999
  · exact block_10000
  · exact block_10001
  · exact block_10002
  · exact block_10003
  · exact block_10004
  · exact block_10005
  · exact block_10006
  · exact block_10007
  · exact block_10008
  · exact block_10009

end BFAsymptotic.ExactNode.CachedNode22
