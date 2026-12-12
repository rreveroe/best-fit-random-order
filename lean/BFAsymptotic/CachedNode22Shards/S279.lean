import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3906 : block 3906 = true := by decide +kernel
private theorem block_3907 : block 3907 = true := by decide +kernel
private theorem block_3908 : block 3908 = true := by decide +kernel
private theorem block_3909 : block 3909 = true := by decide +kernel
private theorem block_3910 : block 3910 = true := by decide +kernel
private theorem block_3911 : block 3911 = true := by decide +kernel
private theorem block_3912 : block 3912 = true := by decide +kernel
private theorem block_3913 : block 3913 = true := by decide +kernel
private theorem block_3914 : block 3914 = true := by decide +kernel
private theorem block_3915 : block 3915 = true := by decide +kernel
private theorem block_3916 : block 3916 = true := by decide +kernel
private theorem block_3917 : block 3917 = true := by decide +kernel
private theorem block_3918 : block 3918 = true := by decide +kernel
private theorem block_3919 : block 3919 = true := by decide +kernel

theorem checked_S279 (b : ℕ) (hl : 3906 ≤ b) (hh : b < 3920) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3906 ∨ b = 3907 ∨ b = 3908 ∨ b = 3909 ∨ b = 3910 ∨ b = 3911 ∨ b = 3912 ∨ b = 3913 ∨ b = 3914 ∨ b = 3915 ∨ b = 3916 ∨ b = 3917 ∨ b = 3918 ∨ b = 3919 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3906
  · exact block_3907
  · exact block_3908
  · exact block_3909
  · exact block_3910
  · exact block_3911
  · exact block_3912
  · exact block_3913
  · exact block_3914
  · exact block_3915
  · exact block_3916
  · exact block_3917
  · exact block_3918
  · exact block_3919

end BFAsymptotic.ExactNode.CachedNode22
