import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6216 : block 6216 = true := by decide +kernel
private theorem block_6217 : block 6217 = true := by decide +kernel
private theorem block_6218 : block 6218 = true := by decide +kernel
private theorem block_6219 : block 6219 = true := by decide +kernel
private theorem block_6220 : block 6220 = true := by decide +kernel
private theorem block_6221 : block 6221 = true := by decide +kernel
private theorem block_6222 : block 6222 = true := by decide +kernel
private theorem block_6223 : block 6223 = true := by decide +kernel
private theorem block_6224 : block 6224 = true := by decide +kernel
private theorem block_6225 : block 6225 = true := by decide +kernel
private theorem block_6226 : block 6226 = true := by decide +kernel
private theorem block_6227 : block 6227 = true := by decide +kernel
private theorem block_6228 : block 6228 = true := by decide +kernel
private theorem block_6229 : block 6229 = true := by decide +kernel

theorem checked_S444 (b : ℕ) (hl : 6216 ≤ b) (hh : b < 6230) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6216 ∨ b = 6217 ∨ b = 6218 ∨ b = 6219 ∨ b = 6220 ∨ b = 6221 ∨ b = 6222 ∨ b = 6223 ∨ b = 6224 ∨ b = 6225 ∨ b = 6226 ∨ b = 6227 ∨ b = 6228 ∨ b = 6229 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6216
  · exact block_6217
  · exact block_6218
  · exact block_6219
  · exact block_6220
  · exact block_6221
  · exact block_6222
  · exact block_6223
  · exact block_6224
  · exact block_6225
  · exact block_6226
  · exact block_6227
  · exact block_6228
  · exact block_6229

end BFAsymptotic.ExactNode.CachedNode22
