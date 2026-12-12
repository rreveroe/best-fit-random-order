import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4257 : block 4257 = true := by decide +kernel
private theorem block_4258 : block 4258 = true := by decide +kernel
private theorem block_4259 : block 4259 = true := by decide +kernel
private theorem block_4260 : block 4260 = true := by decide +kernel
private theorem block_4261 : block 4261 = true := by decide +kernel
private theorem block_4262 : block 4262 = true := by decide +kernel
private theorem block_4263 : block 4263 = true := by decide +kernel
private theorem block_4264 : block 4264 = true := by decide +kernel
private theorem block_4265 : block 4265 = true := by decide +kernel

theorem checked_S473 (b : ℕ) (hl : 4257 ≤ b) (hh : b < 4266) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4257 ∨ b = 4258 ∨ b = 4259 ∨ b = 4260 ∨ b = 4261 ∨ b = 4262 ∨ b = 4263 ∨ b = 4264 ∨ b = 4265 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4257
  · exact block_4258
  · exact block_4259
  · exact block_4260
  · exact block_4261
  · exact block_4262
  · exact block_4263
  · exact block_4264
  · exact block_4265

end BFAsymptotic.ExactNode.CachedNode16
