import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_252 : block 252 = true := by decide +kernel
private theorem block_253 : block 253 = true := by decide +kernel
private theorem block_254 : block 254 = true := by decide +kernel
private theorem block_255 : block 255 = true := by decide +kernel
private theorem block_256 : block 256 = true := by decide +kernel
private theorem block_257 : block 257 = true := by decide +kernel
private theorem block_258 : block 258 = true := by decide +kernel

theorem checked_S036 (b : ℕ) (hl : 252 ≤ b) (hh : b < 259) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 252 ∨ b = 253 ∨ b = 254 ∨ b = 255 ∨ b = 256 ∨ b = 257 ∨ b = 258 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_252
  · exact block_253
  · exact block_254
  · exact block_255
  · exact block_256
  · exact block_257
  · exact block_258

end BFAsymptotic.ExactNode.CachedNode15Sorted
