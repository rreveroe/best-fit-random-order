import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7238 : block 7238 = true := by decide +kernel
private theorem block_7239 : block 7239 = true := by decide +kernel
private theorem block_7240 : block 7240 = true := by decide +kernel
private theorem block_7241 : block 7241 = true := by decide +kernel
private theorem block_7242 : block 7242 = true := by decide +kernel
private theorem block_7243 : block 7243 = true := by decide +kernel
private theorem block_7244 : block 7244 = true := by decide +kernel
private theorem block_7245 : block 7245 = true := by decide +kernel
private theorem block_7246 : block 7246 = true := by decide +kernel
private theorem block_7247 : block 7247 = true := by decide +kernel
private theorem block_7248 : block 7248 = true := by decide +kernel
private theorem block_7249 : block 7249 = true := by decide +kernel
private theorem block_7250 : block 7250 = true := by decide +kernel
private theorem block_7251 : block 7251 = true := by decide +kernel

theorem checked_S517 (b : ℕ) (hl : 7238 ≤ b) (hh : b < 7252) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7238 ∨ b = 7239 ∨ b = 7240 ∨ b = 7241 ∨ b = 7242 ∨ b = 7243 ∨ b = 7244 ∨ b = 7245 ∨ b = 7246 ∨ b = 7247 ∨ b = 7248 ∨ b = 7249 ∨ b = 7250 ∨ b = 7251 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7238
  · exact block_7239
  · exact block_7240
  · exact block_7241
  · exact block_7242
  · exact block_7243
  · exact block_7244
  · exact block_7245
  · exact block_7246
  · exact block_7247
  · exact block_7248
  · exact block_7249
  · exact block_7250
  · exact block_7251

end BFAsymptotic.ExactNode.CachedNode22
