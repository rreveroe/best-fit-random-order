import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4984 : block 4984 = true := by decide +kernel
private theorem block_4985 : block 4985 = true := by decide +kernel
private theorem block_4986 : block 4986 = true := by decide +kernel
private theorem block_4987 : block 4987 = true := by decide +kernel
private theorem block_4988 : block 4988 = true := by decide +kernel
private theorem block_4989 : block 4989 = true := by decide +kernel
private theorem block_4990 : block 4990 = true := by decide +kernel
private theorem block_4991 : block 4991 = true := by decide +kernel
private theorem block_4992 : block 4992 = true := by decide +kernel
private theorem block_4993 : block 4993 = true := by decide +kernel
private theorem block_4994 : block 4994 = true := by decide +kernel
private theorem block_4995 : block 4995 = true := by decide +kernel
private theorem block_4996 : block 4996 = true := by decide +kernel
private theorem block_4997 : block 4997 = true := by decide +kernel

theorem checked_S356 (b : ℕ) (hl : 4984 ≤ b) (hh : b < 4998) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4984 ∨ b = 4985 ∨ b = 4986 ∨ b = 4987 ∨ b = 4988 ∨ b = 4989 ∨ b = 4990 ∨ b = 4991 ∨ b = 4992 ∨ b = 4993 ∨ b = 4994 ∨ b = 4995 ∨ b = 4996 ∨ b = 4997 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4984
  · exact block_4985
  · exact block_4986
  · exact block_4987
  · exact block_4988
  · exact block_4989
  · exact block_4990
  · exact block_4991
  · exact block_4992
  · exact block_4993
  · exact block_4994
  · exact block_4995
  · exact block_4996
  · exact block_4997

end BFAsymptotic.ExactNode.CachedNode22
