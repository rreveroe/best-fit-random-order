import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8134 : block 8134 = true := by decide +kernel
private theorem block_8135 : block 8135 = true := by decide +kernel
private theorem block_8136 : block 8136 = true := by decide +kernel
private theorem block_8137 : block 8137 = true := by decide +kernel
private theorem block_8138 : block 8138 = true := by decide +kernel
private theorem block_8139 : block 8139 = true := by decide +kernel
private theorem block_8140 : block 8140 = true := by decide +kernel
private theorem block_8141 : block 8141 = true := by decide +kernel
private theorem block_8142 : block 8142 = true := by decide +kernel
private theorem block_8143 : block 8143 = true := by decide +kernel
private theorem block_8144 : block 8144 = true := by decide +kernel
private theorem block_8145 : block 8145 = true := by decide +kernel
private theorem block_8146 : block 8146 = true := by decide +kernel
private theorem block_8147 : block 8147 = true := by decide +kernel

theorem checked_S581 (b : ℕ) (hl : 8134 ≤ b) (hh : b < 8148) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8134 ∨ b = 8135 ∨ b = 8136 ∨ b = 8137 ∨ b = 8138 ∨ b = 8139 ∨ b = 8140 ∨ b = 8141 ∨ b = 8142 ∨ b = 8143 ∨ b = 8144 ∨ b = 8145 ∨ b = 8146 ∨ b = 8147 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8134
  · exact block_8135
  · exact block_8136
  · exact block_8137
  · exact block_8138
  · exact block_8139
  · exact block_8140
  · exact block_8141
  · exact block_8142
  · exact block_8143
  · exact block_8144
  · exact block_8145
  · exact block_8146
  · exact block_8147

end BFAsymptotic.ExactNode.CachedNode22
