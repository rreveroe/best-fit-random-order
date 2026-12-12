import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5978 : block 5978 = true := by decide +kernel
private theorem block_5979 : block 5979 = true := by decide +kernel
private theorem block_5980 : block 5980 = true := by decide +kernel
private theorem block_5981 : block 5981 = true := by decide +kernel
private theorem block_5982 : block 5982 = true := by decide +kernel
private theorem block_5983 : block 5983 = true := by decide +kernel
private theorem block_5984 : block 5984 = true := by decide +kernel
private theorem block_5985 : block 5985 = true := by decide +kernel
private theorem block_5986 : block 5986 = true := by decide +kernel
private theorem block_5987 : block 5987 = true := by decide +kernel
private theorem block_5988 : block 5988 = true := by decide +kernel
private theorem block_5989 : block 5989 = true := by decide +kernel
private theorem block_5990 : block 5990 = true := by decide +kernel
private theorem block_5991 : block 5991 = true := by decide +kernel

theorem checked_S427 (b : ℕ) (hl : 5978 ≤ b) (hh : b < 5992) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5978 ∨ b = 5979 ∨ b = 5980 ∨ b = 5981 ∨ b = 5982 ∨ b = 5983 ∨ b = 5984 ∨ b = 5985 ∨ b = 5986 ∨ b = 5987 ∨ b = 5988 ∨ b = 5989 ∨ b = 5990 ∨ b = 5991 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5978
  · exact block_5979
  · exact block_5980
  · exact block_5981
  · exact block_5982
  · exact block_5983
  · exact block_5984
  · exact block_5985
  · exact block_5986
  · exact block_5987
  · exact block_5988
  · exact block_5989
  · exact block_5990
  · exact block_5991

end BFAsymptotic.ExactNode.CachedNode22
