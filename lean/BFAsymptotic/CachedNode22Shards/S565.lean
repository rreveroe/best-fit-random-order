import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7910 : block 7910 = true := by decide +kernel
private theorem block_7911 : block 7911 = true := by decide +kernel
private theorem block_7912 : block 7912 = true := by decide +kernel
private theorem block_7913 : block 7913 = true := by decide +kernel
private theorem block_7914 : block 7914 = true := by decide +kernel
private theorem block_7915 : block 7915 = true := by decide +kernel
private theorem block_7916 : block 7916 = true := by decide +kernel
private theorem block_7917 : block 7917 = true := by decide +kernel
private theorem block_7918 : block 7918 = true := by decide +kernel
private theorem block_7919 : block 7919 = true := by decide +kernel
private theorem block_7920 : block 7920 = true := by decide +kernel
private theorem block_7921 : block 7921 = true := by decide +kernel
private theorem block_7922 : block 7922 = true := by decide +kernel
private theorem block_7923 : block 7923 = true := by decide +kernel

theorem checked_S565 (b : ℕ) (hl : 7910 ≤ b) (hh : b < 7924) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7910 ∨ b = 7911 ∨ b = 7912 ∨ b = 7913 ∨ b = 7914 ∨ b = 7915 ∨ b = 7916 ∨ b = 7917 ∨ b = 7918 ∨ b = 7919 ∨ b = 7920 ∨ b = 7921 ∨ b = 7922 ∨ b = 7923 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7910
  · exact block_7911
  · exact block_7912
  · exact block_7913
  · exact block_7914
  · exact block_7915
  · exact block_7916
  · exact block_7917
  · exact block_7918
  · exact block_7919
  · exact block_7920
  · exact block_7921
  · exact block_7922
  · exact block_7923

end BFAsymptotic.ExactNode.CachedNode22
