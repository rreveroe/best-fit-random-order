import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6370 : block 6370 = true := by decide +kernel
private theorem block_6371 : block 6371 = true := by decide +kernel
private theorem block_6372 : block 6372 = true := by decide +kernel
private theorem block_6373 : block 6373 = true := by decide +kernel
private theorem block_6374 : block 6374 = true := by decide +kernel
private theorem block_6375 : block 6375 = true := by decide +kernel
private theorem block_6376 : block 6376 = true := by decide +kernel
private theorem block_6377 : block 6377 = true := by decide +kernel
private theorem block_6378 : block 6378 = true := by decide +kernel
private theorem block_6379 : block 6379 = true := by decide +kernel
private theorem block_6380 : block 6380 = true := by decide +kernel
private theorem block_6381 : block 6381 = true := by decide +kernel
private theorem block_6382 : block 6382 = true := by decide +kernel
private theorem block_6383 : block 6383 = true := by decide +kernel

theorem checked_S455 (b : ℕ) (hl : 6370 ≤ b) (hh : b < 6384) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6370 ∨ b = 6371 ∨ b = 6372 ∨ b = 6373 ∨ b = 6374 ∨ b = 6375 ∨ b = 6376 ∨ b = 6377 ∨ b = 6378 ∨ b = 6379 ∨ b = 6380 ∨ b = 6381 ∨ b = 6382 ∨ b = 6383 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6370
  · exact block_6371
  · exact block_6372
  · exact block_6373
  · exact block_6374
  · exact block_6375
  · exact block_6376
  · exact block_6377
  · exact block_6378
  · exact block_6379
  · exact block_6380
  · exact block_6381
  · exact block_6382
  · exact block_6383

end BFAsymptotic.ExactNode.CachedNode22
