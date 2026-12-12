import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5418 : block 5418 = true := by decide +kernel
private theorem block_5419 : block 5419 = true := by decide +kernel
private theorem block_5420 : block 5420 = true := by decide +kernel
private theorem block_5421 : block 5421 = true := by decide +kernel
private theorem block_5422 : block 5422 = true := by decide +kernel
private theorem block_5423 : block 5423 = true := by decide +kernel
private theorem block_5424 : block 5424 = true := by decide +kernel
private theorem block_5425 : block 5425 = true := by decide +kernel
private theorem block_5426 : block 5426 = true := by decide +kernel
private theorem block_5427 : block 5427 = true := by decide +kernel
private theorem block_5428 : block 5428 = true := by decide +kernel
private theorem block_5429 : block 5429 = true := by decide +kernel
private theorem block_5430 : block 5430 = true := by decide +kernel
private theorem block_5431 : block 5431 = true := by decide +kernel

theorem checked_S387 (b : ℕ) (hl : 5418 ≤ b) (hh : b < 5432) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5418 ∨ b = 5419 ∨ b = 5420 ∨ b = 5421 ∨ b = 5422 ∨ b = 5423 ∨ b = 5424 ∨ b = 5425 ∨ b = 5426 ∨ b = 5427 ∨ b = 5428 ∨ b = 5429 ∨ b = 5430 ∨ b = 5431 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5418
  · exact block_5419
  · exact block_5420
  · exact block_5421
  · exact block_5422
  · exact block_5423
  · exact block_5424
  · exact block_5425
  · exact block_5426
  · exact block_5427
  · exact block_5428
  · exact block_5429
  · exact block_5430
  · exact block_5431

end BFAsymptotic.ExactNode.CachedNode22
