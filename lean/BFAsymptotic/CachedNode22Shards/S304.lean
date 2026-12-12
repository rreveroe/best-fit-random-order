import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4256 : block 4256 = true := by decide +kernel
private theorem block_4257 : block 4257 = true := by decide +kernel
private theorem block_4258 : block 4258 = true := by decide +kernel
private theorem block_4259 : block 4259 = true := by decide +kernel
private theorem block_4260 : block 4260 = true := by decide +kernel
private theorem block_4261 : block 4261 = true := by decide +kernel
private theorem block_4262 : block 4262 = true := by decide +kernel
private theorem block_4263 : block 4263 = true := by decide +kernel
private theorem block_4264 : block 4264 = true := by decide +kernel
private theorem block_4265 : block 4265 = true := by decide +kernel
private theorem block_4266 : block 4266 = true := by decide +kernel
private theorem block_4267 : block 4267 = true := by decide +kernel
private theorem block_4268 : block 4268 = true := by decide +kernel
private theorem block_4269 : block 4269 = true := by decide +kernel

theorem checked_S304 (b : ℕ) (hl : 4256 ≤ b) (hh : b < 4270) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4256 ∨ b = 4257 ∨ b = 4258 ∨ b = 4259 ∨ b = 4260 ∨ b = 4261 ∨ b = 4262 ∨ b = 4263 ∨ b = 4264 ∨ b = 4265 ∨ b = 4266 ∨ b = 4267 ∨ b = 4268 ∨ b = 4269 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4256
  · exact block_4257
  · exact block_4258
  · exact block_4259
  · exact block_4260
  · exact block_4261
  · exact block_4262
  · exact block_4263
  · exact block_4264
  · exact block_4265
  · exact block_4266
  · exact block_4267
  · exact block_4268
  · exact block_4269

end BFAsymptotic.ExactNode.CachedNode22
