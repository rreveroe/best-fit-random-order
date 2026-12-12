import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11228 : block 11228 = true := by decide +kernel
private theorem block_11229 : block 11229 = true := by decide +kernel
private theorem block_11230 : block 11230 = true := by decide +kernel
private theorem block_11231 : block 11231 = true := by decide +kernel
private theorem block_11232 : block 11232 = true := by decide +kernel
private theorem block_11233 : block 11233 = true := by decide +kernel
private theorem block_11234 : block 11234 = true := by decide +kernel
private theorem block_11235 : block 11235 = true := by decide +kernel
private theorem block_11236 : block 11236 = true := by decide +kernel
private theorem block_11237 : block 11237 = true := by decide +kernel
private theorem block_11238 : block 11238 = true := by decide +kernel
private theorem block_11239 : block 11239 = true := by decide +kernel
private theorem block_11240 : block 11240 = true := by decide +kernel
private theorem block_11241 : block 11241 = true := by decide +kernel

theorem checked_S802 (b : ℕ) (hl : 11228 ≤ b) (hh : b < 11242) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11228 ∨ b = 11229 ∨ b = 11230 ∨ b = 11231 ∨ b = 11232 ∨ b = 11233 ∨ b = 11234 ∨ b = 11235 ∨ b = 11236 ∨ b = 11237 ∨ b = 11238 ∨ b = 11239 ∨ b = 11240 ∨ b = 11241 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11228
  · exact block_11229
  · exact block_11230
  · exact block_11231
  · exact block_11232
  · exact block_11233
  · exact block_11234
  · exact block_11235
  · exact block_11236
  · exact block_11237
  · exact block_11238
  · exact block_11239
  · exact block_11240
  · exact block_11241

end BFAsymptotic.ExactNode.CachedNode22
