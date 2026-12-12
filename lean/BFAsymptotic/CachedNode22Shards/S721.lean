import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10094 : block 10094 = true := by decide +kernel
private theorem block_10095 : block 10095 = true := by decide +kernel
private theorem block_10096 : block 10096 = true := by decide +kernel
private theorem block_10097 : block 10097 = true := by decide +kernel
private theorem block_10098 : block 10098 = true := by decide +kernel
private theorem block_10099 : block 10099 = true := by decide +kernel
private theorem block_10100 : block 10100 = true := by decide +kernel
private theorem block_10101 : block 10101 = true := by decide +kernel
private theorem block_10102 : block 10102 = true := by decide +kernel
private theorem block_10103 : block 10103 = true := by decide +kernel
private theorem block_10104 : block 10104 = true := by decide +kernel
private theorem block_10105 : block 10105 = true := by decide +kernel
private theorem block_10106 : block 10106 = true := by decide +kernel
private theorem block_10107 : block 10107 = true := by decide +kernel

theorem checked_S721 (b : ℕ) (hl : 10094 ≤ b) (hh : b < 10108) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10094 ∨ b = 10095 ∨ b = 10096 ∨ b = 10097 ∨ b = 10098 ∨ b = 10099 ∨ b = 10100 ∨ b = 10101 ∨ b = 10102 ∨ b = 10103 ∨ b = 10104 ∨ b = 10105 ∨ b = 10106 ∨ b = 10107 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10094
  · exact block_10095
  · exact block_10096
  · exact block_10097
  · exact block_10098
  · exact block_10099
  · exact block_10100
  · exact block_10101
  · exact block_10102
  · exact block_10103
  · exact block_10104
  · exact block_10105
  · exact block_10106
  · exact block_10107

end BFAsymptotic.ExactNode.CachedNode22
