import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4365 : block 4365 = true := by decide +kernel
private theorem block_4366 : block 4366 = true := by decide +kernel
private theorem block_4367 : block 4367 = true := by decide +kernel
private theorem block_4368 : block 4368 = true := by decide +kernel
private theorem block_4369 : block 4369 = true := by decide +kernel
private theorem block_4370 : block 4370 = true := by decide +kernel
private theorem block_4371 : block 4371 = true := by decide +kernel
private theorem block_4372 : block 4372 = true := by decide +kernel
private theorem block_4373 : block 4373 = true := by decide +kernel

theorem checked_S485 (b : ℕ) (hl : 4365 ≤ b) (hh : b < 4374) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4365 ∨ b = 4366 ∨ b = 4367 ∨ b = 4368 ∨ b = 4369 ∨ b = 4370 ∨ b = 4371 ∨ b = 4372 ∨ b = 4373 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4365
  · exact block_4366
  · exact block_4367
  · exact block_4368
  · exact block_4369
  · exact block_4370
  · exact block_4371
  · exact block_4372
  · exact block_4373

end BFAsymptotic.ExactNode.CachedNode16
