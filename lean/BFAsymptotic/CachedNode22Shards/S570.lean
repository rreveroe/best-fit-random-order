import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7980 : block 7980 = true := by decide +kernel
private theorem block_7981 : block 7981 = true := by decide +kernel
private theorem block_7982 : block 7982 = true := by decide +kernel
private theorem block_7983 : block 7983 = true := by decide +kernel
private theorem block_7984 : block 7984 = true := by decide +kernel
private theorem block_7985 : block 7985 = true := by decide +kernel
private theorem block_7986 : block 7986 = true := by decide +kernel
private theorem block_7987 : block 7987 = true := by decide +kernel
private theorem block_7988 : block 7988 = true := by decide +kernel
private theorem block_7989 : block 7989 = true := by decide +kernel
private theorem block_7990 : block 7990 = true := by decide +kernel
private theorem block_7991 : block 7991 = true := by decide +kernel
private theorem block_7992 : block 7992 = true := by decide +kernel
private theorem block_7993 : block 7993 = true := by decide +kernel

theorem checked_S570 (b : ℕ) (hl : 7980 ≤ b) (hh : b < 7994) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7980 ∨ b = 7981 ∨ b = 7982 ∨ b = 7983 ∨ b = 7984 ∨ b = 7985 ∨ b = 7986 ∨ b = 7987 ∨ b = 7988 ∨ b = 7989 ∨ b = 7990 ∨ b = 7991 ∨ b = 7992 ∨ b = 7993 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7980
  · exact block_7981
  · exact block_7982
  · exact block_7983
  · exact block_7984
  · exact block_7985
  · exact block_7986
  · exact block_7987
  · exact block_7988
  · exact block_7989
  · exact block_7990
  · exact block_7991
  · exact block_7992
  · exact block_7993

end BFAsymptotic.ExactNode.CachedNode22
