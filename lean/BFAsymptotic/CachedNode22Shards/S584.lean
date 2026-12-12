import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8176 : block 8176 = true := by decide +kernel
private theorem block_8177 : block 8177 = true := by decide +kernel
private theorem block_8178 : block 8178 = true := by decide +kernel
private theorem block_8179 : block 8179 = true := by decide +kernel
private theorem block_8180 : block 8180 = true := by decide +kernel
private theorem block_8181 : block 8181 = true := by decide +kernel
private theorem block_8182 : block 8182 = true := by decide +kernel
private theorem block_8183 : block 8183 = true := by decide +kernel
private theorem block_8184 : block 8184 = true := by decide +kernel
private theorem block_8185 : block 8185 = true := by decide +kernel
private theorem block_8186 : block 8186 = true := by decide +kernel
private theorem block_8187 : block 8187 = true := by decide +kernel
private theorem block_8188 : block 8188 = true := by decide +kernel
private theorem block_8189 : block 8189 = true := by decide +kernel

theorem checked_S584 (b : ℕ) (hl : 8176 ≤ b) (hh : b < 8190) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8176 ∨ b = 8177 ∨ b = 8178 ∨ b = 8179 ∨ b = 8180 ∨ b = 8181 ∨ b = 8182 ∨ b = 8183 ∨ b = 8184 ∨ b = 8185 ∨ b = 8186 ∨ b = 8187 ∨ b = 8188 ∨ b = 8189 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8176
  · exact block_8177
  · exact block_8178
  · exact block_8179
  · exact block_8180
  · exact block_8181
  · exact block_8182
  · exact block_8183
  · exact block_8184
  · exact block_8185
  · exact block_8186
  · exact block_8187
  · exact block_8188
  · exact block_8189

end BFAsymptotic.ExactNode.CachedNode22
