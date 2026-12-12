import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4914 : block 4914 = true := by decide +kernel
private theorem block_4915 : block 4915 = true := by decide +kernel
private theorem block_4916 : block 4916 = true := by decide +kernel
private theorem block_4917 : block 4917 = true := by decide +kernel
private theorem block_4918 : block 4918 = true := by decide +kernel
private theorem block_4919 : block 4919 = true := by decide +kernel
private theorem block_4920 : block 4920 = true := by decide +kernel
private theorem block_4921 : block 4921 = true := by decide +kernel
private theorem block_4922 : block 4922 = true := by decide +kernel
private theorem block_4923 : block 4923 = true := by decide +kernel
private theorem block_4924 : block 4924 = true := by decide +kernel
private theorem block_4925 : block 4925 = true := by decide +kernel
private theorem block_4926 : block 4926 = true := by decide +kernel
private theorem block_4927 : block 4927 = true := by decide +kernel

theorem checked_S351 (b : ℕ) (hl : 4914 ≤ b) (hh : b < 4928) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4914 ∨ b = 4915 ∨ b = 4916 ∨ b = 4917 ∨ b = 4918 ∨ b = 4919 ∨ b = 4920 ∨ b = 4921 ∨ b = 4922 ∨ b = 4923 ∨ b = 4924 ∨ b = 4925 ∨ b = 4926 ∨ b = 4927 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4914
  · exact block_4915
  · exact block_4916
  · exact block_4917
  · exact block_4918
  · exact block_4919
  · exact block_4920
  · exact block_4921
  · exact block_4922
  · exact block_4923
  · exact block_4924
  · exact block_4925
  · exact block_4926
  · exact block_4927

end BFAsymptotic.ExactNode.CachedNode22
