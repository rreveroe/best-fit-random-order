import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3915 : block 3915 = true := by decide +kernel
private theorem block_3916 : block 3916 = true := by decide +kernel
private theorem block_3917 : block 3917 = true := by decide +kernel
private theorem block_3918 : block 3918 = true := by decide +kernel
private theorem block_3919 : block 3919 = true := by decide +kernel
private theorem block_3920 : block 3920 = true := by decide +kernel
private theorem block_3921 : block 3921 = true := by decide +kernel
private theorem block_3922 : block 3922 = true := by decide +kernel
private theorem block_3923 : block 3923 = true := by decide +kernel

theorem checked_S435 (b : ℕ) (hl : 3915 ≤ b) (hh : b < 3924) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3915 ∨ b = 3916 ∨ b = 3917 ∨ b = 3918 ∨ b = 3919 ∨ b = 3920 ∨ b = 3921 ∨ b = 3922 ∨ b = 3923 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3915
  · exact block_3916
  · exact block_3917
  · exact block_3918
  · exact block_3919
  · exact block_3920
  · exact block_3921
  · exact block_3922
  · exact block_3923

end BFAsymptotic.ExactNode.CachedNode16
