import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7784 : block 7784 = true := by decide +kernel
private theorem block_7785 : block 7785 = true := by decide +kernel
private theorem block_7786 : block 7786 = true := by decide +kernel
private theorem block_7787 : block 7787 = true := by decide +kernel
private theorem block_7788 : block 7788 = true := by decide +kernel
private theorem block_7789 : block 7789 = true := by decide +kernel
private theorem block_7790 : block 7790 = true := by decide +kernel
private theorem block_7791 : block 7791 = true := by decide +kernel
private theorem block_7792 : block 7792 = true := by decide +kernel
private theorem block_7793 : block 7793 = true := by decide +kernel
private theorem block_7794 : block 7794 = true := by decide +kernel
private theorem block_7795 : block 7795 = true := by decide +kernel
private theorem block_7796 : block 7796 = true := by decide +kernel
private theorem block_7797 : block 7797 = true := by decide +kernel

theorem checked_S556 (b : ℕ) (hl : 7784 ≤ b) (hh : b < 7798) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7784 ∨ b = 7785 ∨ b = 7786 ∨ b = 7787 ∨ b = 7788 ∨ b = 7789 ∨ b = 7790 ∨ b = 7791 ∨ b = 7792 ∨ b = 7793 ∨ b = 7794 ∨ b = 7795 ∨ b = 7796 ∨ b = 7797 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7784
  · exact block_7785
  · exact block_7786
  · exact block_7787
  · exact block_7788
  · exact block_7789
  · exact block_7790
  · exact block_7791
  · exact block_7792
  · exact block_7793
  · exact block_7794
  · exact block_7795
  · exact block_7796
  · exact block_7797

end BFAsymptotic.ExactNode.CachedNode22
