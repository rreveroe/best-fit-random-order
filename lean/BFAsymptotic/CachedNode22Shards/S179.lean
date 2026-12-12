import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2506 : block 2506 = true := by decide +kernel
private theorem block_2507 : block 2507 = true := by decide +kernel
private theorem block_2508 : block 2508 = true := by decide +kernel
private theorem block_2509 : block 2509 = true := by decide +kernel
private theorem block_2510 : block 2510 = true := by decide +kernel
private theorem block_2511 : block 2511 = true := by decide +kernel
private theorem block_2512 : block 2512 = true := by decide +kernel
private theorem block_2513 : block 2513 = true := by decide +kernel
private theorem block_2514 : block 2514 = true := by decide +kernel
private theorem block_2515 : block 2515 = true := by decide +kernel
private theorem block_2516 : block 2516 = true := by decide +kernel
private theorem block_2517 : block 2517 = true := by decide +kernel
private theorem block_2518 : block 2518 = true := by decide +kernel
private theorem block_2519 : block 2519 = true := by decide +kernel

theorem checked_S179 (b : ℕ) (hl : 2506 ≤ b) (hh : b < 2520) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2506 ∨ b = 2507 ∨ b = 2508 ∨ b = 2509 ∨ b = 2510 ∨ b = 2511 ∨ b = 2512 ∨ b = 2513 ∨ b = 2514 ∨ b = 2515 ∨ b = 2516 ∨ b = 2517 ∨ b = 2518 ∨ b = 2519 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2506
  · exact block_2507
  · exact block_2508
  · exact block_2509
  · exact block_2510
  · exact block_2511
  · exact block_2512
  · exact block_2513
  · exact block_2514
  · exact block_2515
  · exact block_2516
  · exact block_2517
  · exact block_2518
  · exact block_2519

end BFAsymptotic.ExactNode.CachedNode22
