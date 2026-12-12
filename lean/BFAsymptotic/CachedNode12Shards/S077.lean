import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_770 : block 770 = true := by decide +kernel
private theorem block_771 : block 771 = true := by decide +kernel
private theorem block_772 : block 772 = true := by decide +kernel
private theorem block_773 : block 773 = true := by decide +kernel
private theorem block_774 : block 774 = true := by decide +kernel
private theorem block_775 : block 775 = true := by decide +kernel
private theorem block_776 : block 776 = true := by decide +kernel
private theorem block_777 : block 777 = true := by decide +kernel
private theorem block_778 : block 778 = true := by decide +kernel
private theorem block_779 : block 779 = true := by decide +kernel

theorem checked_S077 (b : ℕ) (hl : 770 ≤ b) (hh : b < 780) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 770 ∨ b = 771 ∨ b = 772 ∨ b = 773 ∨ b = 774 ∨ b = 775 ∨ b = 776 ∨ b = 777 ∨ b = 778 ∨ b = 779 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_770
  · exact block_771
  · exact block_772
  · exact block_773
  · exact block_774
  · exact block_775
  · exact block_776
  · exact block_777
  · exact block_778
  · exact block_779

end BFAsymptotic.ExactNode.CachedNode12
