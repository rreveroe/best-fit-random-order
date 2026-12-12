import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10976 : block 10976 = true := by decide +kernel
private theorem block_10977 : block 10977 = true := by decide +kernel
private theorem block_10978 : block 10978 = true := by decide +kernel
private theorem block_10979 : block 10979 = true := by decide +kernel
private theorem block_10980 : block 10980 = true := by decide +kernel
private theorem block_10981 : block 10981 = true := by decide +kernel
private theorem block_10982 : block 10982 = true := by decide +kernel
private theorem block_10983 : block 10983 = true := by decide +kernel
private theorem block_10984 : block 10984 = true := by decide +kernel
private theorem block_10985 : block 10985 = true := by decide +kernel
private theorem block_10986 : block 10986 = true := by decide +kernel
private theorem block_10987 : block 10987 = true := by decide +kernel
private theorem block_10988 : block 10988 = true := by decide +kernel
private theorem block_10989 : block 10989 = true := by decide +kernel

theorem checked_S784 (b : ℕ) (hl : 10976 ≤ b) (hh : b < 10990) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10976 ∨ b = 10977 ∨ b = 10978 ∨ b = 10979 ∨ b = 10980 ∨ b = 10981 ∨ b = 10982 ∨ b = 10983 ∨ b = 10984 ∨ b = 10985 ∨ b = 10986 ∨ b = 10987 ∨ b = 10988 ∨ b = 10989 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10976
  · exact block_10977
  · exact block_10978
  · exact block_10979
  · exact block_10980
  · exact block_10981
  · exact block_10982
  · exact block_10983
  · exact block_10984
  · exact block_10985
  · exact block_10986
  · exact block_10987
  · exact block_10988
  · exact block_10989

end BFAsymptotic.ExactNode.CachedNode22
