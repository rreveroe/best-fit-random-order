import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_238 : block 238 = true := by decide +kernel
private theorem block_239 : block 239 = true := by decide +kernel
private theorem block_240 : block 240 = true := by decide +kernel
private theorem block_241 : block 241 = true := by decide +kernel
private theorem block_242 : block 242 = true := by decide +kernel
private theorem block_243 : block 243 = true := by decide +kernel
private theorem block_244 : block 244 = true := by decide +kernel

theorem checked_S034 (b : ℕ) (hl : 238 ≤ b) (hh : b < 245) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 238 ∨ b = 239 ∨ b = 240 ∨ b = 241 ∨ b = 242 ∨ b = 243 ∨ b = 244 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_238
  · exact block_239
  · exact block_240
  · exact block_241
  · exact block_242
  · exact block_243
  · exact block_244

end BFAsymptotic.ExactNode.CachedNode15Sorted
