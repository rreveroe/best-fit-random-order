import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8330 : block 8330 = true := by decide +kernel
private theorem block_8331 : block 8331 = true := by decide +kernel
private theorem block_8332 : block 8332 = true := by decide +kernel
private theorem block_8333 : block 8333 = true := by decide +kernel
private theorem block_8334 : block 8334 = true := by decide +kernel
private theorem block_8335 : block 8335 = true := by decide +kernel
private theorem block_8336 : block 8336 = true := by decide +kernel
private theorem block_8337 : block 8337 = true := by decide +kernel
private theorem block_8338 : block 8338 = true := by decide +kernel
private theorem block_8339 : block 8339 = true := by decide +kernel
private theorem block_8340 : block 8340 = true := by decide +kernel
private theorem block_8341 : block 8341 = true := by decide +kernel
private theorem block_8342 : block 8342 = true := by decide +kernel
private theorem block_8343 : block 8343 = true := by decide +kernel

theorem checked_S595 (b : ℕ) (hl : 8330 ≤ b) (hh : b < 8344) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8330 ∨ b = 8331 ∨ b = 8332 ∨ b = 8333 ∨ b = 8334 ∨ b = 8335 ∨ b = 8336 ∨ b = 8337 ∨ b = 8338 ∨ b = 8339 ∨ b = 8340 ∨ b = 8341 ∨ b = 8342 ∨ b = 8343 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8330
  · exact block_8331
  · exact block_8332
  · exact block_8333
  · exact block_8334
  · exact block_8335
  · exact block_8336
  · exact block_8337
  · exact block_8338
  · exact block_8339
  · exact block_8340
  · exact block_8341
  · exact block_8342
  · exact block_8343

end BFAsymptotic.ExactNode.CachedNode22
