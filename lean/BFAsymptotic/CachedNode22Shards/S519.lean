import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7266 : block 7266 = true := by decide +kernel
private theorem block_7267 : block 7267 = true := by decide +kernel
private theorem block_7268 : block 7268 = true := by decide +kernel
private theorem block_7269 : block 7269 = true := by decide +kernel
private theorem block_7270 : block 7270 = true := by decide +kernel
private theorem block_7271 : block 7271 = true := by decide +kernel
private theorem block_7272 : block 7272 = true := by decide +kernel
private theorem block_7273 : block 7273 = true := by decide +kernel
private theorem block_7274 : block 7274 = true := by decide +kernel
private theorem block_7275 : block 7275 = true := by decide +kernel
private theorem block_7276 : block 7276 = true := by decide +kernel
private theorem block_7277 : block 7277 = true := by decide +kernel
private theorem block_7278 : block 7278 = true := by decide +kernel
private theorem block_7279 : block 7279 = true := by decide +kernel

theorem checked_S519 (b : ℕ) (hl : 7266 ≤ b) (hh : b < 7280) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7266 ∨ b = 7267 ∨ b = 7268 ∨ b = 7269 ∨ b = 7270 ∨ b = 7271 ∨ b = 7272 ∨ b = 7273 ∨ b = 7274 ∨ b = 7275 ∨ b = 7276 ∨ b = 7277 ∨ b = 7278 ∨ b = 7279 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7266
  · exact block_7267
  · exact block_7268
  · exact block_7269
  · exact block_7270
  · exact block_7271
  · exact block_7272
  · exact block_7273
  · exact block_7274
  · exact block_7275
  · exact block_7276
  · exact block_7277
  · exact block_7278
  · exact block_7279

end BFAsymptotic.ExactNode.CachedNode22
