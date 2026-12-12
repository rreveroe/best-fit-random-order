import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7826 : block 7826 = true := by decide +kernel
private theorem block_7827 : block 7827 = true := by decide +kernel
private theorem block_7828 : block 7828 = true := by decide +kernel
private theorem block_7829 : block 7829 = true := by decide +kernel
private theorem block_7830 : block 7830 = true := by decide +kernel
private theorem block_7831 : block 7831 = true := by decide +kernel
private theorem block_7832 : block 7832 = true := by decide +kernel
private theorem block_7833 : block 7833 = true := by decide +kernel
private theorem block_7834 : block 7834 = true := by decide +kernel
private theorem block_7835 : block 7835 = true := by decide +kernel
private theorem block_7836 : block 7836 = true := by decide +kernel
private theorem block_7837 : block 7837 = true := by decide +kernel
private theorem block_7838 : block 7838 = true := by decide +kernel
private theorem block_7839 : block 7839 = true := by decide +kernel

theorem checked_S559 (b : ℕ) (hl : 7826 ≤ b) (hh : b < 7840) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7826 ∨ b = 7827 ∨ b = 7828 ∨ b = 7829 ∨ b = 7830 ∨ b = 7831 ∨ b = 7832 ∨ b = 7833 ∨ b = 7834 ∨ b = 7835 ∨ b = 7836 ∨ b = 7837 ∨ b = 7838 ∨ b = 7839 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7826
  · exact block_7827
  · exact block_7828
  · exact block_7829
  · exact block_7830
  · exact block_7831
  · exact block_7832
  · exact block_7833
  · exact block_7834
  · exact block_7835
  · exact block_7836
  · exact block_7837
  · exact block_7838
  · exact block_7839

end BFAsymptotic.ExactNode.CachedNode22
