import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4102 : block 4102 = true := by decide +kernel
private theorem block_4103 : block 4103 = true := by decide +kernel
private theorem block_4104 : block 4104 = true := by decide +kernel
private theorem block_4105 : block 4105 = true := by decide +kernel
private theorem block_4106 : block 4106 = true := by decide +kernel
private theorem block_4107 : block 4107 = true := by decide +kernel
private theorem block_4108 : block 4108 = true := by decide +kernel
private theorem block_4109 : block 4109 = true := by decide +kernel
private theorem block_4110 : block 4110 = true := by decide +kernel
private theorem block_4111 : block 4111 = true := by decide +kernel
private theorem block_4112 : block 4112 = true := by decide +kernel
private theorem block_4113 : block 4113 = true := by decide +kernel
private theorem block_4114 : block 4114 = true := by decide +kernel
private theorem block_4115 : block 4115 = true := by decide +kernel

theorem checked_S293 (b : ℕ) (hl : 4102 ≤ b) (hh : b < 4116) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4102 ∨ b = 4103 ∨ b = 4104 ∨ b = 4105 ∨ b = 4106 ∨ b = 4107 ∨ b = 4108 ∨ b = 4109 ∨ b = 4110 ∨ b = 4111 ∨ b = 4112 ∨ b = 4113 ∨ b = 4114 ∨ b = 4115 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4102
  · exact block_4103
  · exact block_4104
  · exact block_4105
  · exact block_4106
  · exact block_4107
  · exact block_4108
  · exact block_4109
  · exact block_4110
  · exact block_4111
  · exact block_4112
  · exact block_4113
  · exact block_4114
  · exact block_4115

end BFAsymptotic.ExactNode.CachedNode22
