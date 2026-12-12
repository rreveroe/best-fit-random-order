import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11312 : block 11312 = true := by decide +kernel
private theorem block_11313 : block 11313 = true := by decide +kernel
private theorem block_11314 : block 11314 = true := by decide +kernel
private theorem block_11315 : block 11315 = true := by decide +kernel
private theorem block_11316 : block 11316 = true := by decide +kernel
private theorem block_11317 : block 11317 = true := by decide +kernel
private theorem block_11318 : block 11318 = true := by decide +kernel
private theorem block_11319 : block 11319 = true := by decide +kernel
private theorem block_11320 : block 11320 = true := by decide +kernel
private theorem block_11321 : block 11321 = true := by decide +kernel
private theorem block_11322 : block 11322 = true := by decide +kernel
private theorem block_11323 : block 11323 = true := by decide +kernel
private theorem block_11324 : block 11324 = true := by decide +kernel
private theorem block_11325 : block 11325 = true := by decide +kernel

theorem checked_S808 (b : ℕ) (hl : 11312 ≤ b) (hh : b < 11326) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11312 ∨ b = 11313 ∨ b = 11314 ∨ b = 11315 ∨ b = 11316 ∨ b = 11317 ∨ b = 11318 ∨ b = 11319 ∨ b = 11320 ∨ b = 11321 ∨ b = 11322 ∨ b = 11323 ∨ b = 11324 ∨ b = 11325 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11312
  · exact block_11313
  · exact block_11314
  · exact block_11315
  · exact block_11316
  · exact block_11317
  · exact block_11318
  · exact block_11319
  · exact block_11320
  · exact block_11321
  · exact block_11322
  · exact block_11323
  · exact block_11324
  · exact block_11325

end BFAsymptotic.ExactNode.CachedNode22
