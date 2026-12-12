import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4578 : block 4578 = true := by decide +kernel
private theorem block_4579 : block 4579 = true := by decide +kernel
private theorem block_4580 : block 4580 = true := by decide +kernel
private theorem block_4581 : block 4581 = true := by decide +kernel
private theorem block_4582 : block 4582 = true := by decide +kernel
private theorem block_4583 : block 4583 = true := by decide +kernel
private theorem block_4584 : block 4584 = true := by decide +kernel
private theorem block_4585 : block 4585 = true := by decide +kernel
private theorem block_4586 : block 4586 = true := by decide +kernel
private theorem block_4587 : block 4587 = true := by decide +kernel
private theorem block_4588 : block 4588 = true := by decide +kernel
private theorem block_4589 : block 4589 = true := by decide +kernel
private theorem block_4590 : block 4590 = true := by decide +kernel
private theorem block_4591 : block 4591 = true := by decide +kernel

theorem checked_S327 (b : ℕ) (hl : 4578 ≤ b) (hh : b < 4592) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4578 ∨ b = 4579 ∨ b = 4580 ∨ b = 4581 ∨ b = 4582 ∨ b = 4583 ∨ b = 4584 ∨ b = 4585 ∨ b = 4586 ∨ b = 4587 ∨ b = 4588 ∨ b = 4589 ∨ b = 4590 ∨ b = 4591 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4578
  · exact block_4579
  · exact block_4580
  · exact block_4581
  · exact block_4582
  · exact block_4583
  · exact block_4584
  · exact block_4585
  · exact block_4586
  · exact block_4587
  · exact block_4588
  · exact block_4589
  · exact block_4590
  · exact block_4591

end BFAsymptotic.ExactNode.CachedNode22
