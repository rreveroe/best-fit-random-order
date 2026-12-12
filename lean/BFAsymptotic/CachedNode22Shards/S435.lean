import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6090 : block 6090 = true := by decide +kernel
private theorem block_6091 : block 6091 = true := by decide +kernel
private theorem block_6092 : block 6092 = true := by decide +kernel
private theorem block_6093 : block 6093 = true := by decide +kernel
private theorem block_6094 : block 6094 = true := by decide +kernel
private theorem block_6095 : block 6095 = true := by decide +kernel
private theorem block_6096 : block 6096 = true := by decide +kernel
private theorem block_6097 : block 6097 = true := by decide +kernel
private theorem block_6098 : block 6098 = true := by decide +kernel
private theorem block_6099 : block 6099 = true := by decide +kernel
private theorem block_6100 : block 6100 = true := by decide +kernel
private theorem block_6101 : block 6101 = true := by decide +kernel
private theorem block_6102 : block 6102 = true := by decide +kernel
private theorem block_6103 : block 6103 = true := by decide +kernel

theorem checked_S435 (b : ℕ) (hl : 6090 ≤ b) (hh : b < 6104) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6090 ∨ b = 6091 ∨ b = 6092 ∨ b = 6093 ∨ b = 6094 ∨ b = 6095 ∨ b = 6096 ∨ b = 6097 ∨ b = 6098 ∨ b = 6099 ∨ b = 6100 ∨ b = 6101 ∨ b = 6102 ∨ b = 6103 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6090
  · exact block_6091
  · exact block_6092
  · exact block_6093
  · exact block_6094
  · exact block_6095
  · exact block_6096
  · exact block_6097
  · exact block_6098
  · exact block_6099
  · exact block_6100
  · exact block_6101
  · exact block_6102
  · exact block_6103

end BFAsymptotic.ExactNode.CachedNode22
