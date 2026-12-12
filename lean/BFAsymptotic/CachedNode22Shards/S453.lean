import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6342 : block 6342 = true := by decide +kernel
private theorem block_6343 : block 6343 = true := by decide +kernel
private theorem block_6344 : block 6344 = true := by decide +kernel
private theorem block_6345 : block 6345 = true := by decide +kernel
private theorem block_6346 : block 6346 = true := by decide +kernel
private theorem block_6347 : block 6347 = true := by decide +kernel
private theorem block_6348 : block 6348 = true := by decide +kernel
private theorem block_6349 : block 6349 = true := by decide +kernel
private theorem block_6350 : block 6350 = true := by decide +kernel
private theorem block_6351 : block 6351 = true := by decide +kernel
private theorem block_6352 : block 6352 = true := by decide +kernel
private theorem block_6353 : block 6353 = true := by decide +kernel
private theorem block_6354 : block 6354 = true := by decide +kernel
private theorem block_6355 : block 6355 = true := by decide +kernel

theorem checked_S453 (b : ℕ) (hl : 6342 ≤ b) (hh : b < 6356) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6342 ∨ b = 6343 ∨ b = 6344 ∨ b = 6345 ∨ b = 6346 ∨ b = 6347 ∨ b = 6348 ∨ b = 6349 ∨ b = 6350 ∨ b = 6351 ∨ b = 6352 ∨ b = 6353 ∨ b = 6354 ∨ b = 6355 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6342
  · exact block_6343
  · exact block_6344
  · exact block_6345
  · exact block_6346
  · exact block_6347
  · exact block_6348
  · exact block_6349
  · exact block_6350
  · exact block_6351
  · exact block_6352
  · exact block_6353
  · exact block_6354
  · exact block_6355

end BFAsymptotic.ExactNode.CachedNode22
