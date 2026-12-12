import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5348 : block 5348 = true := by decide +kernel
private theorem block_5349 : block 5349 = true := by decide +kernel
private theorem block_5350 : block 5350 = true := by decide +kernel
private theorem block_5351 : block 5351 = true := by decide +kernel
private theorem block_5352 : block 5352 = true := by decide +kernel
private theorem block_5353 : block 5353 = true := by decide +kernel
private theorem block_5354 : block 5354 = true := by decide +kernel
private theorem block_5355 : block 5355 = true := by decide +kernel
private theorem block_5356 : block 5356 = true := by decide +kernel
private theorem block_5357 : block 5357 = true := by decide +kernel
private theorem block_5358 : block 5358 = true := by decide +kernel
private theorem block_5359 : block 5359 = true := by decide +kernel
private theorem block_5360 : block 5360 = true := by decide +kernel
private theorem block_5361 : block 5361 = true := by decide +kernel

theorem checked_S382 (b : ℕ) (hl : 5348 ≤ b) (hh : b < 5362) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5348 ∨ b = 5349 ∨ b = 5350 ∨ b = 5351 ∨ b = 5352 ∨ b = 5353 ∨ b = 5354 ∨ b = 5355 ∨ b = 5356 ∨ b = 5357 ∨ b = 5358 ∨ b = 5359 ∨ b = 5360 ∨ b = 5361 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5348
  · exact block_5349
  · exact block_5350
  · exact block_5351
  · exact block_5352
  · exact block_5353
  · exact block_5354
  · exact block_5355
  · exact block_5356
  · exact block_5357
  · exact block_5358
  · exact block_5359
  · exact block_5360
  · exact block_5361

end BFAsymptotic.ExactNode.CachedNode22
