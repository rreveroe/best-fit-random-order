import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2982 : block 2982 = true := by decide +kernel
private theorem block_2983 : block 2983 = true := by decide +kernel
private theorem block_2984 : block 2984 = true := by decide +kernel
private theorem block_2985 : block 2985 = true := by decide +kernel
private theorem block_2986 : block 2986 = true := by decide +kernel
private theorem block_2987 : block 2987 = true := by decide +kernel
private theorem block_2988 : block 2988 = true := by decide +kernel
private theorem block_2989 : block 2989 = true := by decide +kernel
private theorem block_2990 : block 2990 = true := by decide +kernel
private theorem block_2991 : block 2991 = true := by decide +kernel
private theorem block_2992 : block 2992 = true := by decide +kernel
private theorem block_2993 : block 2993 = true := by decide +kernel
private theorem block_2994 : block 2994 = true := by decide +kernel
private theorem block_2995 : block 2995 = true := by decide +kernel

theorem checked_S213 (b : ℕ) (hl : 2982 ≤ b) (hh : b < 2996) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2982 ∨ b = 2983 ∨ b = 2984 ∨ b = 2985 ∨ b = 2986 ∨ b = 2987 ∨ b = 2988 ∨ b = 2989 ∨ b = 2990 ∨ b = 2991 ∨ b = 2992 ∨ b = 2993 ∨ b = 2994 ∨ b = 2995 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2982
  · exact block_2983
  · exact block_2984
  · exact block_2985
  · exact block_2986
  · exact block_2987
  · exact block_2988
  · exact block_2989
  · exact block_2990
  · exact block_2991
  · exact block_2992
  · exact block_2993
  · exact block_2994
  · exact block_2995

end BFAsymptotic.ExactNode.CachedNode22
