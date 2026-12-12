import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10906 : block 10906 = true := by decide +kernel
private theorem block_10907 : block 10907 = true := by decide +kernel
private theorem block_10908 : block 10908 = true := by decide +kernel
private theorem block_10909 : block 10909 = true := by decide +kernel
private theorem block_10910 : block 10910 = true := by decide +kernel
private theorem block_10911 : block 10911 = true := by decide +kernel
private theorem block_10912 : block 10912 = true := by decide +kernel
private theorem block_10913 : block 10913 = true := by decide +kernel
private theorem block_10914 : block 10914 = true := by decide +kernel
private theorem block_10915 : block 10915 = true := by decide +kernel
private theorem block_10916 : block 10916 = true := by decide +kernel
private theorem block_10917 : block 10917 = true := by decide +kernel
private theorem block_10918 : block 10918 = true := by decide +kernel
private theorem block_10919 : block 10919 = true := by decide +kernel

theorem checked_S779 (b : ℕ) (hl : 10906 ≤ b) (hh : b < 10920) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10906 ∨ b = 10907 ∨ b = 10908 ∨ b = 10909 ∨ b = 10910 ∨ b = 10911 ∨ b = 10912 ∨ b = 10913 ∨ b = 10914 ∨ b = 10915 ∨ b = 10916 ∨ b = 10917 ∨ b = 10918 ∨ b = 10919 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10906
  · exact block_10907
  · exact block_10908
  · exact block_10909
  · exact block_10910
  · exact block_10911
  · exact block_10912
  · exact block_10913
  · exact block_10914
  · exact block_10915
  · exact block_10916
  · exact block_10917
  · exact block_10918
  · exact block_10919

end BFAsymptotic.ExactNode.CachedNode22
