import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_259 : block 259 = true := by decide +kernel
private theorem block_260 : block 260 = true := by decide +kernel
private theorem block_261 : block 261 = true := by decide +kernel
private theorem block_262 : block 262 = true := by decide +kernel
private theorem block_263 : block 263 = true := by decide +kernel
private theorem block_264 : block 264 = true := by decide +kernel
private theorem block_265 : block 265 = true := by decide +kernel

theorem checked_S037 (b : ℕ) (hl : 259 ≤ b) (hh : b < 266) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 259 ∨ b = 260 ∨ b = 261 ∨ b = 262 ∨ b = 263 ∨ b = 264 ∨ b = 265 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_259
  · exact block_260
  · exact block_261
  · exact block_262
  · exact block_263
  · exact block_264
  · exact block_265

end BFAsymptotic.ExactNode.CachedNode15Sorted
