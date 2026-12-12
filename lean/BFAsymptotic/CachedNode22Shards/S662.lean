import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9268 : block 9268 = true := by decide +kernel
private theorem block_9269 : block 9269 = true := by decide +kernel
private theorem block_9270 : block 9270 = true := by decide +kernel
private theorem block_9271 : block 9271 = true := by decide +kernel
private theorem block_9272 : block 9272 = true := by decide +kernel
private theorem block_9273 : block 9273 = true := by decide +kernel
private theorem block_9274 : block 9274 = true := by decide +kernel
private theorem block_9275 : block 9275 = true := by decide +kernel
private theorem block_9276 : block 9276 = true := by decide +kernel
private theorem block_9277 : block 9277 = true := by decide +kernel
private theorem block_9278 : block 9278 = true := by decide +kernel
private theorem block_9279 : block 9279 = true := by decide +kernel
private theorem block_9280 : block 9280 = true := by decide +kernel
private theorem block_9281 : block 9281 = true := by decide +kernel

theorem checked_S662 (b : ℕ) (hl : 9268 ≤ b) (hh : b < 9282) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9268 ∨ b = 9269 ∨ b = 9270 ∨ b = 9271 ∨ b = 9272 ∨ b = 9273 ∨ b = 9274 ∨ b = 9275 ∨ b = 9276 ∨ b = 9277 ∨ b = 9278 ∨ b = 9279 ∨ b = 9280 ∨ b = 9281 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9268
  · exact block_9269
  · exact block_9270
  · exact block_9271
  · exact block_9272
  · exact block_9273
  · exact block_9274
  · exact block_9275
  · exact block_9276
  · exact block_9277
  · exact block_9278
  · exact block_9279
  · exact block_9280
  · exact block_9281

end BFAsymptotic.ExactNode.CachedNode22
