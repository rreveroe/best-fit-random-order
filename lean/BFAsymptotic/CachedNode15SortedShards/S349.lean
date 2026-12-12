import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2443 : block 2443 = true := by decide +kernel
private theorem block_2444 : block 2444 = true := by decide +kernel
private theorem block_2445 : block 2445 = true := by decide +kernel
private theorem block_2446 : block 2446 = true := by decide +kernel
private theorem block_2447 : block 2447 = true := by decide +kernel
private theorem block_2448 : block 2448 = true := by decide +kernel
private theorem block_2449 : block 2449 = true := by decide +kernel

theorem checked_S349 (b : ℕ) (hl : 2443 ≤ b) (hh : b < 2450) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2443 ∨ b = 2444 ∨ b = 2445 ∨ b = 2446 ∨ b = 2447 ∨ b = 2448 ∨ b = 2449 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2443
  · exact block_2444
  · exact block_2445
  · exact block_2446
  · exact block_2447
  · exact block_2448
  · exact block_2449

end BFAsymptotic.ExactNode.CachedNode15Sorted
