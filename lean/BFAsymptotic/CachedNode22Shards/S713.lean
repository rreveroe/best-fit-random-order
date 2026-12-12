import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9982 : block 9982 = true := by decide +kernel
private theorem block_9983 : block 9983 = true := by decide +kernel
private theorem block_9984 : block 9984 = true := by decide +kernel
private theorem block_9985 : block 9985 = true := by decide +kernel
private theorem block_9986 : block 9986 = true := by decide +kernel
private theorem block_9987 : block 9987 = true := by decide +kernel
private theorem block_9988 : block 9988 = true := by decide +kernel
private theorem block_9989 : block 9989 = true := by decide +kernel
private theorem block_9990 : block 9990 = true := by decide +kernel
private theorem block_9991 : block 9991 = true := by decide +kernel
private theorem block_9992 : block 9992 = true := by decide +kernel
private theorem block_9993 : block 9993 = true := by decide +kernel
private theorem block_9994 : block 9994 = true := by decide +kernel
private theorem block_9995 : block 9995 = true := by decide +kernel

theorem checked_S713 (b : ℕ) (hl : 9982 ≤ b) (hh : b < 9996) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9982 ∨ b = 9983 ∨ b = 9984 ∨ b = 9985 ∨ b = 9986 ∨ b = 9987 ∨ b = 9988 ∨ b = 9989 ∨ b = 9990 ∨ b = 9991 ∨ b = 9992 ∨ b = 9993 ∨ b = 9994 ∨ b = 9995 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9982
  · exact block_9983
  · exact block_9984
  · exact block_9985
  · exact block_9986
  · exact block_9987
  · exact block_9988
  · exact block_9989
  · exact block_9990
  · exact block_9991
  · exact block_9992
  · exact block_9993
  · exact block_9994
  · exact block_9995

end BFAsymptotic.ExactNode.CachedNode22
