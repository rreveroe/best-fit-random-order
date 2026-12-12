import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3220 : block 3220 = true := by decide +kernel
private theorem block_3221 : block 3221 = true := by decide +kernel
private theorem block_3222 : block 3222 = true := by decide +kernel
private theorem block_3223 : block 3223 = true := by decide +kernel
private theorem block_3224 : block 3224 = true := by decide +kernel
private theorem block_3225 : block 3225 = true := by decide +kernel
private theorem block_3226 : block 3226 = true := by decide +kernel
private theorem block_3227 : block 3227 = true := by decide +kernel
private theorem block_3228 : block 3228 = true := by decide +kernel
private theorem block_3229 : block 3229 = true := by decide +kernel
private theorem block_3230 : block 3230 = true := by decide +kernel
private theorem block_3231 : block 3231 = true := by decide +kernel
private theorem block_3232 : block 3232 = true := by decide +kernel
private theorem block_3233 : block 3233 = true := by decide +kernel

theorem checked_S230 (b : ℕ) (hl : 3220 ≤ b) (hh : b < 3234) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3220 ∨ b = 3221 ∨ b = 3222 ∨ b = 3223 ∨ b = 3224 ∨ b = 3225 ∨ b = 3226 ∨ b = 3227 ∨ b = 3228 ∨ b = 3229 ∨ b = 3230 ∨ b = 3231 ∨ b = 3232 ∨ b = 3233 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3220
  · exact block_3221
  · exact block_3222
  · exact block_3223
  · exact block_3224
  · exact block_3225
  · exact block_3226
  · exact block_3227
  · exact block_3228
  · exact block_3229
  · exact block_3230
  · exact block_3231
  · exact block_3232
  · exact block_3233

end BFAsymptotic.ExactNode.CachedNode22
