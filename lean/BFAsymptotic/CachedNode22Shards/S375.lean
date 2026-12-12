import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5250 : block 5250 = true := by decide +kernel
private theorem block_5251 : block 5251 = true := by decide +kernel
private theorem block_5252 : block 5252 = true := by decide +kernel
private theorem block_5253 : block 5253 = true := by decide +kernel
private theorem block_5254 : block 5254 = true := by decide +kernel
private theorem block_5255 : block 5255 = true := by decide +kernel
private theorem block_5256 : block 5256 = true := by decide +kernel
private theorem block_5257 : block 5257 = true := by decide +kernel
private theorem block_5258 : block 5258 = true := by decide +kernel
private theorem block_5259 : block 5259 = true := by decide +kernel
private theorem block_5260 : block 5260 = true := by decide +kernel
private theorem block_5261 : block 5261 = true := by decide +kernel
private theorem block_5262 : block 5262 = true := by decide +kernel
private theorem block_5263 : block 5263 = true := by decide +kernel

theorem checked_S375 (b : ℕ) (hl : 5250 ≤ b) (hh : b < 5264) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5250 ∨ b = 5251 ∨ b = 5252 ∨ b = 5253 ∨ b = 5254 ∨ b = 5255 ∨ b = 5256 ∨ b = 5257 ∨ b = 5258 ∨ b = 5259 ∨ b = 5260 ∨ b = 5261 ∨ b = 5262 ∨ b = 5263 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5250
  · exact block_5251
  · exact block_5252
  · exact block_5253
  · exact block_5254
  · exact block_5255
  · exact block_5256
  · exact block_5257
  · exact block_5258
  · exact block_5259
  · exact block_5260
  · exact block_5261
  · exact block_5262
  · exact block_5263

end BFAsymptotic.ExactNode.CachedNode22
