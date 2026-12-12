import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6160 : block 6160 = true := by decide +kernel
private theorem block_6161 : block 6161 = true := by decide +kernel
private theorem block_6162 : block 6162 = true := by decide +kernel
private theorem block_6163 : block 6163 = true := by decide +kernel
private theorem block_6164 : block 6164 = true := by decide +kernel
private theorem block_6165 : block 6165 = true := by decide +kernel
private theorem block_6166 : block 6166 = true := by decide +kernel
private theorem block_6167 : block 6167 = true := by decide +kernel
private theorem block_6168 : block 6168 = true := by decide +kernel
private theorem block_6169 : block 6169 = true := by decide +kernel
private theorem block_6170 : block 6170 = true := by decide +kernel
private theorem block_6171 : block 6171 = true := by decide +kernel
private theorem block_6172 : block 6172 = true := by decide +kernel
private theorem block_6173 : block 6173 = true := by decide +kernel

theorem checked_S440 (b : ℕ) (hl : 6160 ≤ b) (hh : b < 6174) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6160 ∨ b = 6161 ∨ b = 6162 ∨ b = 6163 ∨ b = 6164 ∨ b = 6165 ∨ b = 6166 ∨ b = 6167 ∨ b = 6168 ∨ b = 6169 ∨ b = 6170 ∨ b = 6171 ∨ b = 6172 ∨ b = 6173 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6160
  · exact block_6161
  · exact block_6162
  · exact block_6163
  · exact block_6164
  · exact block_6165
  · exact block_6166
  · exact block_6167
  · exact block_6168
  · exact block_6169
  · exact block_6170
  · exact block_6171
  · exact block_6172
  · exact block_6173

end BFAsymptotic.ExactNode.CachedNode22
