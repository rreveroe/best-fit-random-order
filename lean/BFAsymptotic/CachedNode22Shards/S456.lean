import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6384 : block 6384 = true := by decide +kernel
private theorem block_6385 : block 6385 = true := by decide +kernel
private theorem block_6386 : block 6386 = true := by decide +kernel
private theorem block_6387 : block 6387 = true := by decide +kernel
private theorem block_6388 : block 6388 = true := by decide +kernel
private theorem block_6389 : block 6389 = true := by decide +kernel
private theorem block_6390 : block 6390 = true := by decide +kernel
private theorem block_6391 : block 6391 = true := by decide +kernel
private theorem block_6392 : block 6392 = true := by decide +kernel
private theorem block_6393 : block 6393 = true := by decide +kernel
private theorem block_6394 : block 6394 = true := by decide +kernel
private theorem block_6395 : block 6395 = true := by decide +kernel
private theorem block_6396 : block 6396 = true := by decide +kernel
private theorem block_6397 : block 6397 = true := by decide +kernel

theorem checked_S456 (b : ℕ) (hl : 6384 ≤ b) (hh : b < 6398) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6384 ∨ b = 6385 ∨ b = 6386 ∨ b = 6387 ∨ b = 6388 ∨ b = 6389 ∨ b = 6390 ∨ b = 6391 ∨ b = 6392 ∨ b = 6393 ∨ b = 6394 ∨ b = 6395 ∨ b = 6396 ∨ b = 6397 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6384
  · exact block_6385
  · exact block_6386
  · exact block_6387
  · exact block_6388
  · exact block_6389
  · exact block_6390
  · exact block_6391
  · exact block_6392
  · exact block_6393
  · exact block_6394
  · exact block_6395
  · exact block_6396
  · exact block_6397

end BFAsymptotic.ExactNode.CachedNode22
