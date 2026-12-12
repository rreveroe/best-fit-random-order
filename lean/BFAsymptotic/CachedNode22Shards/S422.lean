import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5908 : block 5908 = true := by decide +kernel
private theorem block_5909 : block 5909 = true := by decide +kernel
private theorem block_5910 : block 5910 = true := by decide +kernel
private theorem block_5911 : block 5911 = true := by decide +kernel
private theorem block_5912 : block 5912 = true := by decide +kernel
private theorem block_5913 : block 5913 = true := by decide +kernel
private theorem block_5914 : block 5914 = true := by decide +kernel
private theorem block_5915 : block 5915 = true := by decide +kernel
private theorem block_5916 : block 5916 = true := by decide +kernel
private theorem block_5917 : block 5917 = true := by decide +kernel
private theorem block_5918 : block 5918 = true := by decide +kernel
private theorem block_5919 : block 5919 = true := by decide +kernel
private theorem block_5920 : block 5920 = true := by decide +kernel
private theorem block_5921 : block 5921 = true := by decide +kernel

theorem checked_S422 (b : ℕ) (hl : 5908 ≤ b) (hh : b < 5922) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5908 ∨ b = 5909 ∨ b = 5910 ∨ b = 5911 ∨ b = 5912 ∨ b = 5913 ∨ b = 5914 ∨ b = 5915 ∨ b = 5916 ∨ b = 5917 ∨ b = 5918 ∨ b = 5919 ∨ b = 5920 ∨ b = 5921 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5908
  · exact block_5909
  · exact block_5910
  · exact block_5911
  · exact block_5912
  · exact block_5913
  · exact block_5914
  · exact block_5915
  · exact block_5916
  · exact block_5917
  · exact block_5918
  · exact block_5919
  · exact block_5920
  · exact block_5921

end BFAsymptotic.ExactNode.CachedNode22
