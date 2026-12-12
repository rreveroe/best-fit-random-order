import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10066 : block 10066 = true := by decide +kernel
private theorem block_10067 : block 10067 = true := by decide +kernel
private theorem block_10068 : block 10068 = true := by decide +kernel
private theorem block_10069 : block 10069 = true := by decide +kernel
private theorem block_10070 : block 10070 = true := by decide +kernel
private theorem block_10071 : block 10071 = true := by decide +kernel
private theorem block_10072 : block 10072 = true := by decide +kernel
private theorem block_10073 : block 10073 = true := by decide +kernel
private theorem block_10074 : block 10074 = true := by decide +kernel
private theorem block_10075 : block 10075 = true := by decide +kernel
private theorem block_10076 : block 10076 = true := by decide +kernel
private theorem block_10077 : block 10077 = true := by decide +kernel
private theorem block_10078 : block 10078 = true := by decide +kernel
private theorem block_10079 : block 10079 = true := by decide +kernel

theorem checked_S719 (b : ℕ) (hl : 10066 ≤ b) (hh : b < 10080) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10066 ∨ b = 10067 ∨ b = 10068 ∨ b = 10069 ∨ b = 10070 ∨ b = 10071 ∨ b = 10072 ∨ b = 10073 ∨ b = 10074 ∨ b = 10075 ∨ b = 10076 ∨ b = 10077 ∨ b = 10078 ∨ b = 10079 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10066
  · exact block_10067
  · exact block_10068
  · exact block_10069
  · exact block_10070
  · exact block_10071
  · exact block_10072
  · exact block_10073
  · exact block_10074
  · exact block_10075
  · exact block_10076
  · exact block_10077
  · exact block_10078
  · exact block_10079

end BFAsymptotic.ExactNode.CachedNode22
