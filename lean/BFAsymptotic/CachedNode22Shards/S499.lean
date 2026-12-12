import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6986 : block 6986 = true := by decide +kernel
private theorem block_6987 : block 6987 = true := by decide +kernel
private theorem block_6988 : block 6988 = true := by decide +kernel
private theorem block_6989 : block 6989 = true := by decide +kernel
private theorem block_6990 : block 6990 = true := by decide +kernel
private theorem block_6991 : block 6991 = true := by decide +kernel
private theorem block_6992 : block 6992 = true := by decide +kernel
private theorem block_6993 : block 6993 = true := by decide +kernel
private theorem block_6994 : block 6994 = true := by decide +kernel
private theorem block_6995 : block 6995 = true := by decide +kernel
private theorem block_6996 : block 6996 = true := by decide +kernel
private theorem block_6997 : block 6997 = true := by decide +kernel
private theorem block_6998 : block 6998 = true := by decide +kernel
private theorem block_6999 : block 6999 = true := by decide +kernel

theorem checked_S499 (b : ℕ) (hl : 6986 ≤ b) (hh : b < 7000) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6986 ∨ b = 6987 ∨ b = 6988 ∨ b = 6989 ∨ b = 6990 ∨ b = 6991 ∨ b = 6992 ∨ b = 6993 ∨ b = 6994 ∨ b = 6995 ∨ b = 6996 ∨ b = 6997 ∨ b = 6998 ∨ b = 6999 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6986
  · exact block_6987
  · exact block_6988
  · exact block_6989
  · exact block_6990
  · exact block_6991
  · exact block_6992
  · exact block_6993
  · exact block_6994
  · exact block_6995
  · exact block_6996
  · exact block_6997
  · exact block_6998
  · exact block_6999

end BFAsymptotic.ExactNode.CachedNode22
