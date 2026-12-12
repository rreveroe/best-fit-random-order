import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4311 : block 4311 = true := by decide +kernel
private theorem block_4312 : block 4312 = true := by decide +kernel
private theorem block_4313 : block 4313 = true := by decide +kernel
private theorem block_4314 : block 4314 = true := by decide +kernel
private theorem block_4315 : block 4315 = true := by decide +kernel
private theorem block_4316 : block 4316 = true := by decide +kernel
private theorem block_4317 : block 4317 = true := by decide +kernel
private theorem block_4318 : block 4318 = true := by decide +kernel
private theorem block_4319 : block 4319 = true := by decide +kernel

theorem checked_S479 (b : ℕ) (hl : 4311 ≤ b) (hh : b < 4320) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4311 ∨ b = 4312 ∨ b = 4313 ∨ b = 4314 ∨ b = 4315 ∨ b = 4316 ∨ b = 4317 ∨ b = 4318 ∨ b = 4319 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4311
  · exact block_4312
  · exact block_4313
  · exact block_4314
  · exact block_4315
  · exact block_4316
  · exact block_4317
  · exact block_4318
  · exact block_4319

end BFAsymptotic.ExactNode.CachedNode16
