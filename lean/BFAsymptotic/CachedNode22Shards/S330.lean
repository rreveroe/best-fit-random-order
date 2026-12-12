import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4620 : block 4620 = true := by decide +kernel
private theorem block_4621 : block 4621 = true := by decide +kernel
private theorem block_4622 : block 4622 = true := by decide +kernel
private theorem block_4623 : block 4623 = true := by decide +kernel
private theorem block_4624 : block 4624 = true := by decide +kernel
private theorem block_4625 : block 4625 = true := by decide +kernel
private theorem block_4626 : block 4626 = true := by decide +kernel
private theorem block_4627 : block 4627 = true := by decide +kernel
private theorem block_4628 : block 4628 = true := by decide +kernel
private theorem block_4629 : block 4629 = true := by decide +kernel
private theorem block_4630 : block 4630 = true := by decide +kernel
private theorem block_4631 : block 4631 = true := by decide +kernel
private theorem block_4632 : block 4632 = true := by decide +kernel
private theorem block_4633 : block 4633 = true := by decide +kernel

theorem checked_S330 (b : ℕ) (hl : 4620 ≤ b) (hh : b < 4634) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4620 ∨ b = 4621 ∨ b = 4622 ∨ b = 4623 ∨ b = 4624 ∨ b = 4625 ∨ b = 4626 ∨ b = 4627 ∨ b = 4628 ∨ b = 4629 ∨ b = 4630 ∨ b = 4631 ∨ b = 4632 ∨ b = 4633 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4620
  · exact block_4621
  · exact block_4622
  · exact block_4623
  · exact block_4624
  · exact block_4625
  · exact block_4626
  · exact block_4627
  · exact block_4628
  · exact block_4629
  · exact block_4630
  · exact block_4631
  · exact block_4632
  · exact block_4633

end BFAsymptotic.ExactNode.CachedNode22
