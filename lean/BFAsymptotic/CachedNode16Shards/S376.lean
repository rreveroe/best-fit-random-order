import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3384 : block 3384 = true := by decide +kernel
private theorem block_3385 : block 3385 = true := by decide +kernel
private theorem block_3386 : block 3386 = true := by decide +kernel
private theorem block_3387 : block 3387 = true := by decide +kernel
private theorem block_3388 : block 3388 = true := by decide +kernel
private theorem block_3389 : block 3389 = true := by decide +kernel
private theorem block_3390 : block 3390 = true := by decide +kernel
private theorem block_3391 : block 3391 = true := by decide +kernel
private theorem block_3392 : block 3392 = true := by decide +kernel

theorem checked_S376 (b : ℕ) (hl : 3384 ≤ b) (hh : b < 3393) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3384 ∨ b = 3385 ∨ b = 3386 ∨ b = 3387 ∨ b = 3388 ∨ b = 3389 ∨ b = 3390 ∨ b = 3391 ∨ b = 3392 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3384
  · exact block_3385
  · exact block_3386
  · exact block_3387
  · exact block_3388
  · exact block_3389
  · exact block_3390
  · exact block_3391
  · exact block_3392

end BFAsymptotic.ExactNode.CachedNode16
