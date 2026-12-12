import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10416 : block 10416 = true := by decide +kernel
private theorem block_10417 : block 10417 = true := by decide +kernel
private theorem block_10418 : block 10418 = true := by decide +kernel
private theorem block_10419 : block 10419 = true := by decide +kernel
private theorem block_10420 : block 10420 = true := by decide +kernel
private theorem block_10421 : block 10421 = true := by decide +kernel
private theorem block_10422 : block 10422 = true := by decide +kernel
private theorem block_10423 : block 10423 = true := by decide +kernel
private theorem block_10424 : block 10424 = true := by decide +kernel
private theorem block_10425 : block 10425 = true := by decide +kernel
private theorem block_10426 : block 10426 = true := by decide +kernel
private theorem block_10427 : block 10427 = true := by decide +kernel
private theorem block_10428 : block 10428 = true := by decide +kernel
private theorem block_10429 : block 10429 = true := by decide +kernel

theorem checked_S744 (b : ℕ) (hl : 10416 ≤ b) (hh : b < 10430) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10416 ∨ b = 10417 ∨ b = 10418 ∨ b = 10419 ∨ b = 10420 ∨ b = 10421 ∨ b = 10422 ∨ b = 10423 ∨ b = 10424 ∨ b = 10425 ∨ b = 10426 ∨ b = 10427 ∨ b = 10428 ∨ b = 10429 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10416
  · exact block_10417
  · exact block_10418
  · exact block_10419
  · exact block_10420
  · exact block_10421
  · exact block_10422
  · exact block_10423
  · exact block_10424
  · exact block_10425
  · exact block_10426
  · exact block_10427
  · exact block_10428
  · exact block_10429

end BFAsymptotic.ExactNode.CachedNode22
