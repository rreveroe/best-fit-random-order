import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3231 : block 3231 = true := by decide +kernel
private theorem block_3232 : block 3232 = true := by decide +kernel
private theorem block_3233 : block 3233 = true := by decide +kernel
private theorem block_3234 : block 3234 = true := by decide +kernel
private theorem block_3235 : block 3235 = true := by decide +kernel
private theorem block_3236 : block 3236 = true := by decide +kernel
private theorem block_3237 : block 3237 = true := by decide +kernel
private theorem block_3238 : block 3238 = true := by decide +kernel
private theorem block_3239 : block 3239 = true := by decide +kernel

theorem checked_S359 (b : ℕ) (hl : 3231 ≤ b) (hh : b < 3240) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3231 ∨ b = 3232 ∨ b = 3233 ∨ b = 3234 ∨ b = 3235 ∨ b = 3236 ∨ b = 3237 ∨ b = 3238 ∨ b = 3239 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3231
  · exact block_3232
  · exact block_3233
  · exact block_3234
  · exact block_3235
  · exact block_3236
  · exact block_3237
  · exact block_3238
  · exact block_3239

end BFAsymptotic.ExactNode.CachedNode16
