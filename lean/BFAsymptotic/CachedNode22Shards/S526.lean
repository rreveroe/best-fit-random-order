import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7364 : block 7364 = true := by decide +kernel
private theorem block_7365 : block 7365 = true := by decide +kernel
private theorem block_7366 : block 7366 = true := by decide +kernel
private theorem block_7367 : block 7367 = true := by decide +kernel
private theorem block_7368 : block 7368 = true := by decide +kernel
private theorem block_7369 : block 7369 = true := by decide +kernel
private theorem block_7370 : block 7370 = true := by decide +kernel
private theorem block_7371 : block 7371 = true := by decide +kernel
private theorem block_7372 : block 7372 = true := by decide +kernel
private theorem block_7373 : block 7373 = true := by decide +kernel
private theorem block_7374 : block 7374 = true := by decide +kernel
private theorem block_7375 : block 7375 = true := by decide +kernel
private theorem block_7376 : block 7376 = true := by decide +kernel
private theorem block_7377 : block 7377 = true := by decide +kernel

theorem checked_S526 (b : ℕ) (hl : 7364 ≤ b) (hh : b < 7378) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7364 ∨ b = 7365 ∨ b = 7366 ∨ b = 7367 ∨ b = 7368 ∨ b = 7369 ∨ b = 7370 ∨ b = 7371 ∨ b = 7372 ∨ b = 7373 ∨ b = 7374 ∨ b = 7375 ∨ b = 7376 ∨ b = 7377 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7364
  · exact block_7365
  · exact block_7366
  · exact block_7367
  · exact block_7368
  · exact block_7369
  · exact block_7370
  · exact block_7371
  · exact block_7372
  · exact block_7373
  · exact block_7374
  · exact block_7375
  · exact block_7376
  · exact block_7377

end BFAsymptotic.ExactNode.CachedNode22
