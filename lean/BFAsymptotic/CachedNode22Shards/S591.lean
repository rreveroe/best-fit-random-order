import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8274 : block 8274 = true := by decide +kernel
private theorem block_8275 : block 8275 = true := by decide +kernel
private theorem block_8276 : block 8276 = true := by decide +kernel
private theorem block_8277 : block 8277 = true := by decide +kernel
private theorem block_8278 : block 8278 = true := by decide +kernel
private theorem block_8279 : block 8279 = true := by decide +kernel
private theorem block_8280 : block 8280 = true := by decide +kernel
private theorem block_8281 : block 8281 = true := by decide +kernel
private theorem block_8282 : block 8282 = true := by decide +kernel
private theorem block_8283 : block 8283 = true := by decide +kernel
private theorem block_8284 : block 8284 = true := by decide +kernel
private theorem block_8285 : block 8285 = true := by decide +kernel
private theorem block_8286 : block 8286 = true := by decide +kernel
private theorem block_8287 : block 8287 = true := by decide +kernel

theorem checked_S591 (b : ℕ) (hl : 8274 ≤ b) (hh : b < 8288) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8274 ∨ b = 8275 ∨ b = 8276 ∨ b = 8277 ∨ b = 8278 ∨ b = 8279 ∨ b = 8280 ∨ b = 8281 ∨ b = 8282 ∨ b = 8283 ∨ b = 8284 ∨ b = 8285 ∨ b = 8286 ∨ b = 8287 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8274
  · exact block_8275
  · exact block_8276
  · exact block_8277
  · exact block_8278
  · exact block_8279
  · exact block_8280
  · exact block_8281
  · exact block_8282
  · exact block_8283
  · exact block_8284
  · exact block_8285
  · exact block_8286
  · exact block_8287

end BFAsymptotic.ExactNode.CachedNode22
