import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_245 : block 245 = true := by decide +kernel
private theorem block_246 : block 246 = true := by decide +kernel
private theorem block_247 : block 247 = true := by decide +kernel
private theorem block_248 : block 248 = true := by decide +kernel
private theorem block_249 : block 249 = true := by decide +kernel
private theorem block_250 : block 250 = true := by decide +kernel
private theorem block_251 : block 251 = true := by decide +kernel

theorem checked_S035 (b : ℕ) (hl : 245 ≤ b) (hh : b < 252) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 245 ∨ b = 246 ∨ b = 247 ∨ b = 248 ∨ b = 249 ∨ b = 250 ∨ b = 251 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_245
  · exact block_246
  · exact block_247
  · exact block_248
  · exact block_249
  · exact block_250
  · exact block_251

end BFAsymptotic.ExactNode.CachedNode15Sorted
