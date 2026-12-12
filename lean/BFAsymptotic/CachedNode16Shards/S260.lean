import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2340 : block 2340 = true := by decide +kernel
private theorem block_2341 : block 2341 = true := by decide +kernel
private theorem block_2342 : block 2342 = true := by decide +kernel
private theorem block_2343 : block 2343 = true := by decide +kernel
private theorem block_2344 : block 2344 = true := by decide +kernel
private theorem block_2345 : block 2345 = true := by decide +kernel
private theorem block_2346 : block 2346 = true := by decide +kernel
private theorem block_2347 : block 2347 = true := by decide +kernel
private theorem block_2348 : block 2348 = true := by decide +kernel

theorem checked_S260 (b : ℕ) (hl : 2340 ≤ b) (hh : b < 2349) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2340 ∨ b = 2341 ∨ b = 2342 ∨ b = 2343 ∨ b = 2344 ∨ b = 2345 ∨ b = 2346 ∨ b = 2347 ∨ b = 2348 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2340
  · exact block_2341
  · exact block_2342
  · exact block_2343
  · exact block_2344
  · exact block_2345
  · exact block_2346
  · exact block_2347
  · exact block_2348

end BFAsymptotic.ExactNode.CachedNode16
