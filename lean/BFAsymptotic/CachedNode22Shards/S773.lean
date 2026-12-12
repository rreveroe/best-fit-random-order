import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10822 : block 10822 = true := by decide +kernel
private theorem block_10823 : block 10823 = true := by decide +kernel
private theorem block_10824 : block 10824 = true := by decide +kernel
private theorem block_10825 : block 10825 = true := by decide +kernel
private theorem block_10826 : block 10826 = true := by decide +kernel
private theorem block_10827 : block 10827 = true := by decide +kernel
private theorem block_10828 : block 10828 = true := by decide +kernel
private theorem block_10829 : block 10829 = true := by decide +kernel
private theorem block_10830 : block 10830 = true := by decide +kernel
private theorem block_10831 : block 10831 = true := by decide +kernel
private theorem block_10832 : block 10832 = true := by decide +kernel
private theorem block_10833 : block 10833 = true := by decide +kernel
private theorem block_10834 : block 10834 = true := by decide +kernel
private theorem block_10835 : block 10835 = true := by decide +kernel

theorem checked_S773 (b : ℕ) (hl : 10822 ≤ b) (hh : b < 10836) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10822 ∨ b = 10823 ∨ b = 10824 ∨ b = 10825 ∨ b = 10826 ∨ b = 10827 ∨ b = 10828 ∨ b = 10829 ∨ b = 10830 ∨ b = 10831 ∨ b = 10832 ∨ b = 10833 ∨ b = 10834 ∨ b = 10835 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10822
  · exact block_10823
  · exact block_10824
  · exact block_10825
  · exact block_10826
  · exact block_10827
  · exact block_10828
  · exact block_10829
  · exact block_10830
  · exact block_10831
  · exact block_10832
  · exact block_10833
  · exact block_10834
  · exact block_10835

end BFAsymptotic.ExactNode.CachedNode22
