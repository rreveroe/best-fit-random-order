import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4401 : block 4401 = true := by decide +kernel
private theorem block_4402 : block 4402 = true := by decide +kernel
private theorem block_4403 : block 4403 = true := by decide +kernel
private theorem block_4404 : block 4404 = true := by decide +kernel
private theorem block_4405 : block 4405 = true := by decide +kernel
private theorem block_4406 : block 4406 = true := by decide +kernel
private theorem block_4407 : block 4407 = true := by decide +kernel
private theorem block_4408 : block 4408 = true := by decide +kernel
private theorem block_4409 : block 4409 = true := by decide +kernel

theorem checked_S489 (b : ℕ) (hl : 4401 ≤ b) (hh : b < 4410) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4401 ∨ b = 4402 ∨ b = 4403 ∨ b = 4404 ∨ b = 4405 ∨ b = 4406 ∨ b = 4407 ∨ b = 4408 ∨ b = 4409 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4401
  · exact block_4402
  · exact block_4403
  · exact block_4404
  · exact block_4405
  · exact block_4406
  · exact block_4407
  · exact block_4408
  · exact block_4409

end BFAsymptotic.ExactNode.CachedNode16
