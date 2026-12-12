import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10528 : block 10528 = true := by decide +kernel
private theorem block_10529 : block 10529 = true := by decide +kernel
private theorem block_10530 : block 10530 = true := by decide +kernel
private theorem block_10531 : block 10531 = true := by decide +kernel
private theorem block_10532 : block 10532 = true := by decide +kernel
private theorem block_10533 : block 10533 = true := by decide +kernel
private theorem block_10534 : block 10534 = true := by decide +kernel
private theorem block_10535 : block 10535 = true := by decide +kernel
private theorem block_10536 : block 10536 = true := by decide +kernel
private theorem block_10537 : block 10537 = true := by decide +kernel
private theorem block_10538 : block 10538 = true := by decide +kernel
private theorem block_10539 : block 10539 = true := by decide +kernel
private theorem block_10540 : block 10540 = true := by decide +kernel
private theorem block_10541 : block 10541 = true := by decide +kernel

theorem checked_S752 (b : ℕ) (hl : 10528 ≤ b) (hh : b < 10542) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10528 ∨ b = 10529 ∨ b = 10530 ∨ b = 10531 ∨ b = 10532 ∨ b = 10533 ∨ b = 10534 ∨ b = 10535 ∨ b = 10536 ∨ b = 10537 ∨ b = 10538 ∨ b = 10539 ∨ b = 10540 ∨ b = 10541 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10528
  · exact block_10529
  · exact block_10530
  · exact block_10531
  · exact block_10532
  · exact block_10533
  · exact block_10534
  · exact block_10535
  · exact block_10536
  · exact block_10537
  · exact block_10538
  · exact block_10539
  · exact block_10540
  · exact block_10541

end BFAsymptotic.ExactNode.CachedNode22
