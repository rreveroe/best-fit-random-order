import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8092 : block 8092 = true := by decide +kernel
private theorem block_8093 : block 8093 = true := by decide +kernel
private theorem block_8094 : block 8094 = true := by decide +kernel
private theorem block_8095 : block 8095 = true := by decide +kernel
private theorem block_8096 : block 8096 = true := by decide +kernel
private theorem block_8097 : block 8097 = true := by decide +kernel
private theorem block_8098 : block 8098 = true := by decide +kernel
private theorem block_8099 : block 8099 = true := by decide +kernel
private theorem block_8100 : block 8100 = true := by decide +kernel
private theorem block_8101 : block 8101 = true := by decide +kernel
private theorem block_8102 : block 8102 = true := by decide +kernel
private theorem block_8103 : block 8103 = true := by decide +kernel
private theorem block_8104 : block 8104 = true := by decide +kernel
private theorem block_8105 : block 8105 = true := by decide +kernel

theorem checked_S578 (b : ℕ) (hl : 8092 ≤ b) (hh : b < 8106) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8092 ∨ b = 8093 ∨ b = 8094 ∨ b = 8095 ∨ b = 8096 ∨ b = 8097 ∨ b = 8098 ∨ b = 8099 ∨ b = 8100 ∨ b = 8101 ∨ b = 8102 ∨ b = 8103 ∨ b = 8104 ∨ b = 8105 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8092
  · exact block_8093
  · exact block_8094
  · exact block_8095
  · exact block_8096
  · exact block_8097
  · exact block_8098
  · exact block_8099
  · exact block_8100
  · exact block_8101
  · exact block_8102
  · exact block_8103
  · exact block_8104
  · exact block_8105

end BFAsymptotic.ExactNode.CachedNode22
