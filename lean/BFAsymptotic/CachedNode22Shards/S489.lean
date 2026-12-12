import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6846 : block 6846 = true := by decide +kernel
private theorem block_6847 : block 6847 = true := by decide +kernel
private theorem block_6848 : block 6848 = true := by decide +kernel
private theorem block_6849 : block 6849 = true := by decide +kernel
private theorem block_6850 : block 6850 = true := by decide +kernel
private theorem block_6851 : block 6851 = true := by decide +kernel
private theorem block_6852 : block 6852 = true := by decide +kernel
private theorem block_6853 : block 6853 = true := by decide +kernel
private theorem block_6854 : block 6854 = true := by decide +kernel
private theorem block_6855 : block 6855 = true := by decide +kernel
private theorem block_6856 : block 6856 = true := by decide +kernel
private theorem block_6857 : block 6857 = true := by decide +kernel
private theorem block_6858 : block 6858 = true := by decide +kernel
private theorem block_6859 : block 6859 = true := by decide +kernel

theorem checked_S489 (b : ℕ) (hl : 6846 ≤ b) (hh : b < 6860) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6846 ∨ b = 6847 ∨ b = 6848 ∨ b = 6849 ∨ b = 6850 ∨ b = 6851 ∨ b = 6852 ∨ b = 6853 ∨ b = 6854 ∨ b = 6855 ∨ b = 6856 ∨ b = 6857 ∨ b = 6858 ∨ b = 6859 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6846
  · exact block_6847
  · exact block_6848
  · exact block_6849
  · exact block_6850
  · exact block_6851
  · exact block_6852
  · exact block_6853
  · exact block_6854
  · exact block_6855
  · exact block_6856
  · exact block_6857
  · exact block_6858
  · exact block_6859

end BFAsymptotic.ExactNode.CachedNode22
