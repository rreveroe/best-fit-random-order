import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5236 : block 5236 = true := by decide +kernel
private theorem block_5237 : block 5237 = true := by decide +kernel
private theorem block_5238 : block 5238 = true := by decide +kernel
private theorem block_5239 : block 5239 = true := by decide +kernel
private theorem block_5240 : block 5240 = true := by decide +kernel
private theorem block_5241 : block 5241 = true := by decide +kernel
private theorem block_5242 : block 5242 = true := by decide +kernel
private theorem block_5243 : block 5243 = true := by decide +kernel
private theorem block_5244 : block 5244 = true := by decide +kernel
private theorem block_5245 : block 5245 = true := by decide +kernel
private theorem block_5246 : block 5246 = true := by decide +kernel
private theorem block_5247 : block 5247 = true := by decide +kernel
private theorem block_5248 : block 5248 = true := by decide +kernel
private theorem block_5249 : block 5249 = true := by decide +kernel

theorem checked_S374 (b : ℕ) (hl : 5236 ≤ b) (hh : b < 5250) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5236 ∨ b = 5237 ∨ b = 5238 ∨ b = 5239 ∨ b = 5240 ∨ b = 5241 ∨ b = 5242 ∨ b = 5243 ∨ b = 5244 ∨ b = 5245 ∨ b = 5246 ∨ b = 5247 ∨ b = 5248 ∨ b = 5249 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5236
  · exact block_5237
  · exact block_5238
  · exact block_5239
  · exact block_5240
  · exact block_5241
  · exact block_5242
  · exact block_5243
  · exact block_5244
  · exact block_5245
  · exact block_5246
  · exact block_5247
  · exact block_5248
  · exact block_5249

end BFAsymptotic.ExactNode.CachedNode22
