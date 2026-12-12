import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2436 : block 2436 = true := by decide +kernel
private theorem block_2437 : block 2437 = true := by decide +kernel
private theorem block_2438 : block 2438 = true := by decide +kernel
private theorem block_2439 : block 2439 = true := by decide +kernel
private theorem block_2440 : block 2440 = true := by decide +kernel
private theorem block_2441 : block 2441 = true := by decide +kernel
private theorem block_2442 : block 2442 = true := by decide +kernel
private theorem block_2443 : block 2443 = true := by decide +kernel
private theorem block_2444 : block 2444 = true := by decide +kernel
private theorem block_2445 : block 2445 = true := by decide +kernel
private theorem block_2446 : block 2446 = true := by decide +kernel
private theorem block_2447 : block 2447 = true := by decide +kernel
private theorem block_2448 : block 2448 = true := by decide +kernel
private theorem block_2449 : block 2449 = true := by decide +kernel

theorem checked_S174 (b : ℕ) (hl : 2436 ≤ b) (hh : b < 2450) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2436 ∨ b = 2437 ∨ b = 2438 ∨ b = 2439 ∨ b = 2440 ∨ b = 2441 ∨ b = 2442 ∨ b = 2443 ∨ b = 2444 ∨ b = 2445 ∨ b = 2446 ∨ b = 2447 ∨ b = 2448 ∨ b = 2449 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2436
  · exact block_2437
  · exact block_2438
  · exact block_2439
  · exact block_2440
  · exact block_2441
  · exact block_2442
  · exact block_2443
  · exact block_2444
  · exact block_2445
  · exact block_2446
  · exact block_2447
  · exact block_2448
  · exact block_2449

end BFAsymptotic.ExactNode.CachedNode22
