import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3249 : block 3249 = true := by decide +kernel
private theorem block_3250 : block 3250 = true := by decide +kernel
private theorem block_3251 : block 3251 = true := by decide +kernel
private theorem block_3252 : block 3252 = true := by decide +kernel
private theorem block_3253 : block 3253 = true := by decide +kernel
private theorem block_3254 : block 3254 = true := by decide +kernel
private theorem block_3255 : block 3255 = true := by decide +kernel
private theorem block_3256 : block 3256 = true := by decide +kernel
private theorem block_3257 : block 3257 = true := by decide +kernel

theorem checked_S361 (b : ℕ) (hl : 3249 ≤ b) (hh : b < 3258) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3249 ∨ b = 3250 ∨ b = 3251 ∨ b = 3252 ∨ b = 3253 ∨ b = 3254 ∨ b = 3255 ∨ b = 3256 ∨ b = 3257 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3249
  · exact block_3250
  · exact block_3251
  · exact block_3252
  · exact block_3253
  · exact block_3254
  · exact block_3255
  · exact block_3256
  · exact block_3257

end BFAsymptotic.ExactNode.CachedNode16
