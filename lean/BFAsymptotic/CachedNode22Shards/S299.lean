import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4186 : block 4186 = true := by decide +kernel
private theorem block_4187 : block 4187 = true := by decide +kernel
private theorem block_4188 : block 4188 = true := by decide +kernel
private theorem block_4189 : block 4189 = true := by decide +kernel
private theorem block_4190 : block 4190 = true := by decide +kernel
private theorem block_4191 : block 4191 = true := by decide +kernel
private theorem block_4192 : block 4192 = true := by decide +kernel
private theorem block_4193 : block 4193 = true := by decide +kernel
private theorem block_4194 : block 4194 = true := by decide +kernel
private theorem block_4195 : block 4195 = true := by decide +kernel
private theorem block_4196 : block 4196 = true := by decide +kernel
private theorem block_4197 : block 4197 = true := by decide +kernel
private theorem block_4198 : block 4198 = true := by decide +kernel
private theorem block_4199 : block 4199 = true := by decide +kernel

theorem checked_S299 (b : ℕ) (hl : 4186 ≤ b) (hh : b < 4200) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4186 ∨ b = 4187 ∨ b = 4188 ∨ b = 4189 ∨ b = 4190 ∨ b = 4191 ∨ b = 4192 ∨ b = 4193 ∨ b = 4194 ∨ b = 4195 ∨ b = 4196 ∨ b = 4197 ∨ b = 4198 ∨ b = 4199 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4186
  · exact block_4187
  · exact block_4188
  · exact block_4189
  · exact block_4190
  · exact block_4191
  · exact block_4192
  · exact block_4193
  · exact block_4194
  · exact block_4195
  · exact block_4196
  · exact block_4197
  · exact block_4198
  · exact block_4199

end BFAsymptotic.ExactNode.CachedNode22
