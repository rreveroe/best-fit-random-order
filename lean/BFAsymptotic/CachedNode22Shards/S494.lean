import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6916 : block 6916 = true := by decide +kernel
private theorem block_6917 : block 6917 = true := by decide +kernel
private theorem block_6918 : block 6918 = true := by decide +kernel
private theorem block_6919 : block 6919 = true := by decide +kernel
private theorem block_6920 : block 6920 = true := by decide +kernel
private theorem block_6921 : block 6921 = true := by decide +kernel
private theorem block_6922 : block 6922 = true := by decide +kernel
private theorem block_6923 : block 6923 = true := by decide +kernel
private theorem block_6924 : block 6924 = true := by decide +kernel
private theorem block_6925 : block 6925 = true := by decide +kernel
private theorem block_6926 : block 6926 = true := by decide +kernel
private theorem block_6927 : block 6927 = true := by decide +kernel
private theorem block_6928 : block 6928 = true := by decide +kernel
private theorem block_6929 : block 6929 = true := by decide +kernel

theorem checked_S494 (b : ℕ) (hl : 6916 ≤ b) (hh : b < 6930) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6916 ∨ b = 6917 ∨ b = 6918 ∨ b = 6919 ∨ b = 6920 ∨ b = 6921 ∨ b = 6922 ∨ b = 6923 ∨ b = 6924 ∨ b = 6925 ∨ b = 6926 ∨ b = 6927 ∨ b = 6928 ∨ b = 6929 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6916
  · exact block_6917
  · exact block_6918
  · exact block_6919
  · exact block_6920
  · exact block_6921
  · exact block_6922
  · exact block_6923
  · exact block_6924
  · exact block_6925
  · exact block_6926
  · exact block_6927
  · exact block_6928
  · exact block_6929

end BFAsymptotic.ExactNode.CachedNode22
