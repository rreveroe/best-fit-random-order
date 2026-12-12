import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2422 : block 2422 = true := by decide +kernel
private theorem block_2423 : block 2423 = true := by decide +kernel
private theorem block_2424 : block 2424 = true := by decide +kernel
private theorem block_2425 : block 2425 = true := by decide +kernel
private theorem block_2426 : block 2426 = true := by decide +kernel
private theorem block_2427 : block 2427 = true := by decide +kernel
private theorem block_2428 : block 2428 = true := by decide +kernel
private theorem block_2429 : block 2429 = true := by decide +kernel
private theorem block_2430 : block 2430 = true := by decide +kernel
private theorem block_2431 : block 2431 = true := by decide +kernel
private theorem block_2432 : block 2432 = true := by decide +kernel
private theorem block_2433 : block 2433 = true := by decide +kernel
private theorem block_2434 : block 2434 = true := by decide +kernel
private theorem block_2435 : block 2435 = true := by decide +kernel

theorem checked_S173 (b : ℕ) (hl : 2422 ≤ b) (hh : b < 2436) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2422 ∨ b = 2423 ∨ b = 2424 ∨ b = 2425 ∨ b = 2426 ∨ b = 2427 ∨ b = 2428 ∨ b = 2429 ∨ b = 2430 ∨ b = 2431 ∨ b = 2432 ∨ b = 2433 ∨ b = 2434 ∨ b = 2435 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2422
  · exact block_2423
  · exact block_2424
  · exact block_2425
  · exact block_2426
  · exact block_2427
  · exact block_2428
  · exact block_2429
  · exact block_2430
  · exact block_2431
  · exact block_2432
  · exact block_2433
  · exact block_2434
  · exact block_2435

end BFAsymptotic.ExactNode.CachedNode22
