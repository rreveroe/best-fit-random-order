import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8918 : block 8918 = true := by decide +kernel
private theorem block_8919 : block 8919 = true := by decide +kernel
private theorem block_8920 : block 8920 = true := by decide +kernel
private theorem block_8921 : block 8921 = true := by decide +kernel
private theorem block_8922 : block 8922 = true := by decide +kernel
private theorem block_8923 : block 8923 = true := by decide +kernel
private theorem block_8924 : block 8924 = true := by decide +kernel
private theorem block_8925 : block 8925 = true := by decide +kernel
private theorem block_8926 : block 8926 = true := by decide +kernel
private theorem block_8927 : block 8927 = true := by decide +kernel
private theorem block_8928 : block 8928 = true := by decide +kernel
private theorem block_8929 : block 8929 = true := by decide +kernel
private theorem block_8930 : block 8930 = true := by decide +kernel
private theorem block_8931 : block 8931 = true := by decide +kernel

theorem checked_S637 (b : ℕ) (hl : 8918 ≤ b) (hh : b < 8932) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8918 ∨ b = 8919 ∨ b = 8920 ∨ b = 8921 ∨ b = 8922 ∨ b = 8923 ∨ b = 8924 ∨ b = 8925 ∨ b = 8926 ∨ b = 8927 ∨ b = 8928 ∨ b = 8929 ∨ b = 8930 ∨ b = 8931 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8918
  · exact block_8919
  · exact block_8920
  · exact block_8921
  · exact block_8922
  · exact block_8923
  · exact block_8924
  · exact block_8925
  · exact block_8926
  · exact block_8927
  · exact block_8928
  · exact block_8929
  · exact block_8930
  · exact block_8931

end BFAsymptotic.ExactNode.CachedNode22
