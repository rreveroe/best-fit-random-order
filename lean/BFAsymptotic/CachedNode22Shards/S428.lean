import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5992 : block 5992 = true := by decide +kernel
private theorem block_5993 : block 5993 = true := by decide +kernel
private theorem block_5994 : block 5994 = true := by decide +kernel
private theorem block_5995 : block 5995 = true := by decide +kernel
private theorem block_5996 : block 5996 = true := by decide +kernel
private theorem block_5997 : block 5997 = true := by decide +kernel
private theorem block_5998 : block 5998 = true := by decide +kernel
private theorem block_5999 : block 5999 = true := by decide +kernel
private theorem block_6000 : block 6000 = true := by decide +kernel
private theorem block_6001 : block 6001 = true := by decide +kernel
private theorem block_6002 : block 6002 = true := by decide +kernel
private theorem block_6003 : block 6003 = true := by decide +kernel
private theorem block_6004 : block 6004 = true := by decide +kernel
private theorem block_6005 : block 6005 = true := by decide +kernel

theorem checked_S428 (b : ℕ) (hl : 5992 ≤ b) (hh : b < 6006) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5992 ∨ b = 5993 ∨ b = 5994 ∨ b = 5995 ∨ b = 5996 ∨ b = 5997 ∨ b = 5998 ∨ b = 5999 ∨ b = 6000 ∨ b = 6001 ∨ b = 6002 ∨ b = 6003 ∨ b = 6004 ∨ b = 6005 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5992
  · exact block_5993
  · exact block_5994
  · exact block_5995
  · exact block_5996
  · exact block_5997
  · exact block_5998
  · exact block_5999
  · exact block_6000
  · exact block_6001
  · exact block_6002
  · exact block_6003
  · exact block_6004
  · exact block_6005

end BFAsymptotic.ExactNode.CachedNode22
