import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10836 : block 10836 = true := by decide +kernel
private theorem block_10837 : block 10837 = true := by decide +kernel
private theorem block_10838 : block 10838 = true := by decide +kernel
private theorem block_10839 : block 10839 = true := by decide +kernel
private theorem block_10840 : block 10840 = true := by decide +kernel
private theorem block_10841 : block 10841 = true := by decide +kernel
private theorem block_10842 : block 10842 = true := by decide +kernel
private theorem block_10843 : block 10843 = true := by decide +kernel
private theorem block_10844 : block 10844 = true := by decide +kernel
private theorem block_10845 : block 10845 = true := by decide +kernel
private theorem block_10846 : block 10846 = true := by decide +kernel
private theorem block_10847 : block 10847 = true := by decide +kernel
private theorem block_10848 : block 10848 = true := by decide +kernel
private theorem block_10849 : block 10849 = true := by decide +kernel

theorem checked_S774 (b : ℕ) (hl : 10836 ≤ b) (hh : b < 10850) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10836 ∨ b = 10837 ∨ b = 10838 ∨ b = 10839 ∨ b = 10840 ∨ b = 10841 ∨ b = 10842 ∨ b = 10843 ∨ b = 10844 ∨ b = 10845 ∨ b = 10846 ∨ b = 10847 ∨ b = 10848 ∨ b = 10849 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10836
  · exact block_10837
  · exact block_10838
  · exact block_10839
  · exact block_10840
  · exact block_10841
  · exact block_10842
  · exact block_10843
  · exact block_10844
  · exact block_10845
  · exact block_10846
  · exact block_10847
  · exact block_10848
  · exact block_10849

end BFAsymptotic.ExactNode.CachedNode22
