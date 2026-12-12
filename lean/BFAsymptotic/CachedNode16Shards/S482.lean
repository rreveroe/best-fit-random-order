import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4338 : block 4338 = true := by decide +kernel
private theorem block_4339 : block 4339 = true := by decide +kernel
private theorem block_4340 : block 4340 = true := by decide +kernel
private theorem block_4341 : block 4341 = true := by decide +kernel
private theorem block_4342 : block 4342 = true := by decide +kernel
private theorem block_4343 : block 4343 = true := by decide +kernel
private theorem block_4344 : block 4344 = true := by decide +kernel
private theorem block_4345 : block 4345 = true := by decide +kernel
private theorem block_4346 : block 4346 = true := by decide +kernel

theorem checked_S482 (b : ℕ) (hl : 4338 ≤ b) (hh : b < 4347) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4338 ∨ b = 4339 ∨ b = 4340 ∨ b = 4341 ∨ b = 4342 ∨ b = 4343 ∨ b = 4344 ∨ b = 4345 ∨ b = 4346 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4338
  · exact block_4339
  · exact block_4340
  · exact block_4341
  · exact block_4342
  · exact block_4343
  · exact block_4344
  · exact block_4345
  · exact block_4346

end BFAsymptotic.ExactNode.CachedNode16
