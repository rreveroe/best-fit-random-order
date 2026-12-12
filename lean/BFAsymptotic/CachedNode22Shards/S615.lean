import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8610 : block 8610 = true := by decide +kernel
private theorem block_8611 : block 8611 = true := by decide +kernel
private theorem block_8612 : block 8612 = true := by decide +kernel
private theorem block_8613 : block 8613 = true := by decide +kernel
private theorem block_8614 : block 8614 = true := by decide +kernel
private theorem block_8615 : block 8615 = true := by decide +kernel
private theorem block_8616 : block 8616 = true := by decide +kernel
private theorem block_8617 : block 8617 = true := by decide +kernel
private theorem block_8618 : block 8618 = true := by decide +kernel
private theorem block_8619 : block 8619 = true := by decide +kernel
private theorem block_8620 : block 8620 = true := by decide +kernel
private theorem block_8621 : block 8621 = true := by decide +kernel
private theorem block_8622 : block 8622 = true := by decide +kernel
private theorem block_8623 : block 8623 = true := by decide +kernel

theorem checked_S615 (b : ℕ) (hl : 8610 ≤ b) (hh : b < 8624) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8610 ∨ b = 8611 ∨ b = 8612 ∨ b = 8613 ∨ b = 8614 ∨ b = 8615 ∨ b = 8616 ∨ b = 8617 ∨ b = 8618 ∨ b = 8619 ∨ b = 8620 ∨ b = 8621 ∨ b = 8622 ∨ b = 8623 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8610
  · exact block_8611
  · exact block_8612
  · exact block_8613
  · exact block_8614
  · exact block_8615
  · exact block_8616
  · exact block_8617
  · exact block_8618
  · exact block_8619
  · exact block_8620
  · exact block_8621
  · exact block_8622
  · exact block_8623

end BFAsymptotic.ExactNode.CachedNode22
