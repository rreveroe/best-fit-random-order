import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5222 : block 5222 = true := by decide +kernel
private theorem block_5223 : block 5223 = true := by decide +kernel
private theorem block_5224 : block 5224 = true := by decide +kernel
private theorem block_5225 : block 5225 = true := by decide +kernel
private theorem block_5226 : block 5226 = true := by decide +kernel
private theorem block_5227 : block 5227 = true := by decide +kernel
private theorem block_5228 : block 5228 = true := by decide +kernel
private theorem block_5229 : block 5229 = true := by decide +kernel
private theorem block_5230 : block 5230 = true := by decide +kernel
private theorem block_5231 : block 5231 = true := by decide +kernel
private theorem block_5232 : block 5232 = true := by decide +kernel
private theorem block_5233 : block 5233 = true := by decide +kernel
private theorem block_5234 : block 5234 = true := by decide +kernel
private theorem block_5235 : block 5235 = true := by decide +kernel

theorem checked_S373 (b : ℕ) (hl : 5222 ≤ b) (hh : b < 5236) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5222 ∨ b = 5223 ∨ b = 5224 ∨ b = 5225 ∨ b = 5226 ∨ b = 5227 ∨ b = 5228 ∨ b = 5229 ∨ b = 5230 ∨ b = 5231 ∨ b = 5232 ∨ b = 5233 ∨ b = 5234 ∨ b = 5235 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5222
  · exact block_5223
  · exact block_5224
  · exact block_5225
  · exact block_5226
  · exact block_5227
  · exact block_5228
  · exact block_5229
  · exact block_5230
  · exact block_5231
  · exact block_5232
  · exact block_5233
  · exact block_5234
  · exact block_5235

end BFAsymptotic.ExactNode.CachedNode22
