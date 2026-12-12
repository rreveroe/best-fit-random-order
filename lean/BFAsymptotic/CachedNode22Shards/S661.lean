import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9254 : block 9254 = true := by decide +kernel
private theorem block_9255 : block 9255 = true := by decide +kernel
private theorem block_9256 : block 9256 = true := by decide +kernel
private theorem block_9257 : block 9257 = true := by decide +kernel
private theorem block_9258 : block 9258 = true := by decide +kernel
private theorem block_9259 : block 9259 = true := by decide +kernel
private theorem block_9260 : block 9260 = true := by decide +kernel
private theorem block_9261 : block 9261 = true := by decide +kernel
private theorem block_9262 : block 9262 = true := by decide +kernel
private theorem block_9263 : block 9263 = true := by decide +kernel
private theorem block_9264 : block 9264 = true := by decide +kernel
private theorem block_9265 : block 9265 = true := by decide +kernel
private theorem block_9266 : block 9266 = true := by decide +kernel
private theorem block_9267 : block 9267 = true := by decide +kernel

theorem checked_S661 (b : ℕ) (hl : 9254 ≤ b) (hh : b < 9268) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9254 ∨ b = 9255 ∨ b = 9256 ∨ b = 9257 ∨ b = 9258 ∨ b = 9259 ∨ b = 9260 ∨ b = 9261 ∨ b = 9262 ∨ b = 9263 ∨ b = 9264 ∨ b = 9265 ∨ b = 9266 ∨ b = 9267 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9254
  · exact block_9255
  · exact block_9256
  · exact block_9257
  · exact block_9258
  · exact block_9259
  · exact block_9260
  · exact block_9261
  · exact block_9262
  · exact block_9263
  · exact block_9264
  · exact block_9265
  · exact block_9266
  · exact block_9267

end BFAsymptotic.ExactNode.CachedNode22
