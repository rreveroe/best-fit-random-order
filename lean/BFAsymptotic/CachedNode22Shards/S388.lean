import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5432 : block 5432 = true := by decide +kernel
private theorem block_5433 : block 5433 = true := by decide +kernel
private theorem block_5434 : block 5434 = true := by decide +kernel
private theorem block_5435 : block 5435 = true := by decide +kernel
private theorem block_5436 : block 5436 = true := by decide +kernel
private theorem block_5437 : block 5437 = true := by decide +kernel
private theorem block_5438 : block 5438 = true := by decide +kernel
private theorem block_5439 : block 5439 = true := by decide +kernel
private theorem block_5440 : block 5440 = true := by decide +kernel
private theorem block_5441 : block 5441 = true := by decide +kernel
private theorem block_5442 : block 5442 = true := by decide +kernel
private theorem block_5443 : block 5443 = true := by decide +kernel
private theorem block_5444 : block 5444 = true := by decide +kernel
private theorem block_5445 : block 5445 = true := by decide +kernel

theorem checked_S388 (b : ℕ) (hl : 5432 ≤ b) (hh : b < 5446) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5432 ∨ b = 5433 ∨ b = 5434 ∨ b = 5435 ∨ b = 5436 ∨ b = 5437 ∨ b = 5438 ∨ b = 5439 ∨ b = 5440 ∨ b = 5441 ∨ b = 5442 ∨ b = 5443 ∨ b = 5444 ∨ b = 5445 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5432
  · exact block_5433
  · exact block_5434
  · exact block_5435
  · exact block_5436
  · exact block_5437
  · exact block_5438
  · exact block_5439
  · exact block_5440
  · exact block_5441
  · exact block_5442
  · exact block_5443
  · exact block_5444
  · exact block_5445

end BFAsymptotic.ExactNode.CachedNode22
