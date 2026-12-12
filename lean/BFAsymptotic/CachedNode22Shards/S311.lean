import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4354 : block 4354 = true := by decide +kernel
private theorem block_4355 : block 4355 = true := by decide +kernel
private theorem block_4356 : block 4356 = true := by decide +kernel
private theorem block_4357 : block 4357 = true := by decide +kernel
private theorem block_4358 : block 4358 = true := by decide +kernel
private theorem block_4359 : block 4359 = true := by decide +kernel
private theorem block_4360 : block 4360 = true := by decide +kernel
private theorem block_4361 : block 4361 = true := by decide +kernel
private theorem block_4362 : block 4362 = true := by decide +kernel
private theorem block_4363 : block 4363 = true := by decide +kernel
private theorem block_4364 : block 4364 = true := by decide +kernel
private theorem block_4365 : block 4365 = true := by decide +kernel
private theorem block_4366 : block 4366 = true := by decide +kernel
private theorem block_4367 : block 4367 = true := by decide +kernel

theorem checked_S311 (b : ℕ) (hl : 4354 ≤ b) (hh : b < 4368) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4354 ∨ b = 4355 ∨ b = 4356 ∨ b = 4357 ∨ b = 4358 ∨ b = 4359 ∨ b = 4360 ∨ b = 4361 ∨ b = 4362 ∨ b = 4363 ∨ b = 4364 ∨ b = 4365 ∨ b = 4366 ∨ b = 4367 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4354
  · exact block_4355
  · exact block_4356
  · exact block_4357
  · exact block_4358
  · exact block_4359
  · exact block_4360
  · exact block_4361
  · exact block_4362
  · exact block_4363
  · exact block_4364
  · exact block_4365
  · exact block_4366
  · exact block_4367

end BFAsymptotic.ExactNode.CachedNode22
