import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8988 : block 8988 = true := by decide +kernel
private theorem block_8989 : block 8989 = true := by decide +kernel
private theorem block_8990 : block 8990 = true := by decide +kernel
private theorem block_8991 : block 8991 = true := by decide +kernel
private theorem block_8992 : block 8992 = true := by decide +kernel
private theorem block_8993 : block 8993 = true := by decide +kernel
private theorem block_8994 : block 8994 = true := by decide +kernel
private theorem block_8995 : block 8995 = true := by decide +kernel
private theorem block_8996 : block 8996 = true := by decide +kernel
private theorem block_8997 : block 8997 = true := by decide +kernel
private theorem block_8998 : block 8998 = true := by decide +kernel
private theorem block_8999 : block 8999 = true := by decide +kernel
private theorem block_9000 : block 9000 = true := by decide +kernel
private theorem block_9001 : block 9001 = true := by decide +kernel

theorem checked_S642 (b : ℕ) (hl : 8988 ≤ b) (hh : b < 9002) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8988 ∨ b = 8989 ∨ b = 8990 ∨ b = 8991 ∨ b = 8992 ∨ b = 8993 ∨ b = 8994 ∨ b = 8995 ∨ b = 8996 ∨ b = 8997 ∨ b = 8998 ∨ b = 8999 ∨ b = 9000 ∨ b = 9001 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8988
  · exact block_8989
  · exact block_8990
  · exact block_8991
  · exact block_8992
  · exact block_8993
  · exact block_8994
  · exact block_8995
  · exact block_8996
  · exact block_8997
  · exact block_8998
  · exact block_8999
  · exact block_9000
  · exact block_9001

end BFAsymptotic.ExactNode.CachedNode22
