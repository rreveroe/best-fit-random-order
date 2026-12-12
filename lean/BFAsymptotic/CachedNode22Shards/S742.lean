import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10388 : block 10388 = true := by decide +kernel
private theorem block_10389 : block 10389 = true := by decide +kernel
private theorem block_10390 : block 10390 = true := by decide +kernel
private theorem block_10391 : block 10391 = true := by decide +kernel
private theorem block_10392 : block 10392 = true := by decide +kernel
private theorem block_10393 : block 10393 = true := by decide +kernel
private theorem block_10394 : block 10394 = true := by decide +kernel
private theorem block_10395 : block 10395 = true := by decide +kernel
private theorem block_10396 : block 10396 = true := by decide +kernel
private theorem block_10397 : block 10397 = true := by decide +kernel
private theorem block_10398 : block 10398 = true := by decide +kernel
private theorem block_10399 : block 10399 = true := by decide +kernel
private theorem block_10400 : block 10400 = true := by decide +kernel
private theorem block_10401 : block 10401 = true := by decide +kernel

theorem checked_S742 (b : ℕ) (hl : 10388 ≤ b) (hh : b < 10402) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10388 ∨ b = 10389 ∨ b = 10390 ∨ b = 10391 ∨ b = 10392 ∨ b = 10393 ∨ b = 10394 ∨ b = 10395 ∨ b = 10396 ∨ b = 10397 ∨ b = 10398 ∨ b = 10399 ∨ b = 10400 ∨ b = 10401 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10388
  · exact block_10389
  · exact block_10390
  · exact block_10391
  · exact block_10392
  · exact block_10393
  · exact block_10394
  · exact block_10395
  · exact block_10396
  · exact block_10397
  · exact block_10398
  · exact block_10399
  · exact block_10400
  · exact block_10401

end BFAsymptotic.ExactNode.CachedNode22
