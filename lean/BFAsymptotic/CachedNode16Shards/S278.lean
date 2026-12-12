import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2502 : block 2502 = true := by decide +kernel
private theorem block_2503 : block 2503 = true := by decide +kernel
private theorem block_2504 : block 2504 = true := by decide +kernel
private theorem block_2505 : block 2505 = true := by decide +kernel
private theorem block_2506 : block 2506 = true := by decide +kernel
private theorem block_2507 : block 2507 = true := by decide +kernel
private theorem block_2508 : block 2508 = true := by decide +kernel
private theorem block_2509 : block 2509 = true := by decide +kernel
private theorem block_2510 : block 2510 = true := by decide +kernel

theorem checked_S278 (b : ℕ) (hl : 2502 ≤ b) (hh : b < 2511) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2502 ∨ b = 2503 ∨ b = 2504 ∨ b = 2505 ∨ b = 2506 ∨ b = 2507 ∨ b = 2508 ∨ b = 2509 ∨ b = 2510 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2502
  · exact block_2503
  · exact block_2504
  · exact block_2505
  · exact block_2506
  · exact block_2507
  · exact block_2508
  · exact block_2509
  · exact block_2510

end BFAsymptotic.ExactNode.CachedNode16
