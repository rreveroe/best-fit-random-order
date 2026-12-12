import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10850 : block 10850 = true := by decide +kernel
private theorem block_10851 : block 10851 = true := by decide +kernel
private theorem block_10852 : block 10852 = true := by decide +kernel
private theorem block_10853 : block 10853 = true := by decide +kernel
private theorem block_10854 : block 10854 = true := by decide +kernel
private theorem block_10855 : block 10855 = true := by decide +kernel
private theorem block_10856 : block 10856 = true := by decide +kernel
private theorem block_10857 : block 10857 = true := by decide +kernel
private theorem block_10858 : block 10858 = true := by decide +kernel
private theorem block_10859 : block 10859 = true := by decide +kernel
private theorem block_10860 : block 10860 = true := by decide +kernel
private theorem block_10861 : block 10861 = true := by decide +kernel
private theorem block_10862 : block 10862 = true := by decide +kernel
private theorem block_10863 : block 10863 = true := by decide +kernel

theorem checked_S775 (b : ℕ) (hl : 10850 ≤ b) (hh : b < 10864) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10850 ∨ b = 10851 ∨ b = 10852 ∨ b = 10853 ∨ b = 10854 ∨ b = 10855 ∨ b = 10856 ∨ b = 10857 ∨ b = 10858 ∨ b = 10859 ∨ b = 10860 ∨ b = 10861 ∨ b = 10862 ∨ b = 10863 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10850
  · exact block_10851
  · exact block_10852
  · exact block_10853
  · exact block_10854
  · exact block_10855
  · exact block_10856
  · exact block_10857
  · exact block_10858
  · exact block_10859
  · exact block_10860
  · exact block_10861
  · exact block_10862
  · exact block_10863

end BFAsymptotic.ExactNode.CachedNode22
