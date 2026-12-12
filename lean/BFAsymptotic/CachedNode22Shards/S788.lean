import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11032 : block 11032 = true := by decide +kernel
private theorem block_11033 : block 11033 = true := by decide +kernel
private theorem block_11034 : block 11034 = true := by decide +kernel
private theorem block_11035 : block 11035 = true := by decide +kernel
private theorem block_11036 : block 11036 = true := by decide +kernel
private theorem block_11037 : block 11037 = true := by decide +kernel
private theorem block_11038 : block 11038 = true := by decide +kernel
private theorem block_11039 : block 11039 = true := by decide +kernel
private theorem block_11040 : block 11040 = true := by decide +kernel
private theorem block_11041 : block 11041 = true := by decide +kernel
private theorem block_11042 : block 11042 = true := by decide +kernel
private theorem block_11043 : block 11043 = true := by decide +kernel
private theorem block_11044 : block 11044 = true := by decide +kernel
private theorem block_11045 : block 11045 = true := by decide +kernel

theorem checked_S788 (b : ℕ) (hl : 11032 ≤ b) (hh : b < 11046) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11032 ∨ b = 11033 ∨ b = 11034 ∨ b = 11035 ∨ b = 11036 ∨ b = 11037 ∨ b = 11038 ∨ b = 11039 ∨ b = 11040 ∨ b = 11041 ∨ b = 11042 ∨ b = 11043 ∨ b = 11044 ∨ b = 11045 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11032
  · exact block_11033
  · exact block_11034
  · exact block_11035
  · exact block_11036
  · exact block_11037
  · exact block_11038
  · exact block_11039
  · exact block_11040
  · exact block_11041
  · exact block_11042
  · exact block_11043
  · exact block_11044
  · exact block_11045

end BFAsymptotic.ExactNode.CachedNode22
