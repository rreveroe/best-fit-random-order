import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10990 : block 10990 = true := by decide +kernel
private theorem block_10991 : block 10991 = true := by decide +kernel
private theorem block_10992 : block 10992 = true := by decide +kernel
private theorem block_10993 : block 10993 = true := by decide +kernel
private theorem block_10994 : block 10994 = true := by decide +kernel
private theorem block_10995 : block 10995 = true := by decide +kernel
private theorem block_10996 : block 10996 = true := by decide +kernel
private theorem block_10997 : block 10997 = true := by decide +kernel
private theorem block_10998 : block 10998 = true := by decide +kernel
private theorem block_10999 : block 10999 = true := by decide +kernel
private theorem block_11000 : block 11000 = true := by decide +kernel
private theorem block_11001 : block 11001 = true := by decide +kernel
private theorem block_11002 : block 11002 = true := by decide +kernel
private theorem block_11003 : block 11003 = true := by decide +kernel

theorem checked_S785 (b : ℕ) (hl : 10990 ≤ b) (hh : b < 11004) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10990 ∨ b = 10991 ∨ b = 10992 ∨ b = 10993 ∨ b = 10994 ∨ b = 10995 ∨ b = 10996 ∨ b = 10997 ∨ b = 10998 ∨ b = 10999 ∨ b = 11000 ∨ b = 11001 ∨ b = 11002 ∨ b = 11003 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10990
  · exact block_10991
  · exact block_10992
  · exact block_10993
  · exact block_10994
  · exact block_10995
  · exact block_10996
  · exact block_10997
  · exact block_10998
  · exact block_10999
  · exact block_11000
  · exact block_11001
  · exact block_11002
  · exact block_11003

end BFAsymptotic.ExactNode.CachedNode22
