import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6258 : block 6258 = true := by decide +kernel
private theorem block_6259 : block 6259 = true := by decide +kernel
private theorem block_6260 : block 6260 = true := by decide +kernel
private theorem block_6261 : block 6261 = true := by decide +kernel
private theorem block_6262 : block 6262 = true := by decide +kernel
private theorem block_6263 : block 6263 = true := by decide +kernel
private theorem block_6264 : block 6264 = true := by decide +kernel
private theorem block_6265 : block 6265 = true := by decide +kernel
private theorem block_6266 : block 6266 = true := by decide +kernel
private theorem block_6267 : block 6267 = true := by decide +kernel
private theorem block_6268 : block 6268 = true := by decide +kernel
private theorem block_6269 : block 6269 = true := by decide +kernel
private theorem block_6270 : block 6270 = true := by decide +kernel
private theorem block_6271 : block 6271 = true := by decide +kernel

theorem checked_S447 (b : ℕ) (hl : 6258 ≤ b) (hh : b < 6272) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6258 ∨ b = 6259 ∨ b = 6260 ∨ b = 6261 ∨ b = 6262 ∨ b = 6263 ∨ b = 6264 ∨ b = 6265 ∨ b = 6266 ∨ b = 6267 ∨ b = 6268 ∨ b = 6269 ∨ b = 6270 ∨ b = 6271 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6258
  · exact block_6259
  · exact block_6260
  · exact block_6261
  · exact block_6262
  · exact block_6263
  · exact block_6264
  · exact block_6265
  · exact block_6266
  · exact block_6267
  · exact block_6268
  · exact block_6269
  · exact block_6270
  · exact block_6271

end BFAsymptotic.ExactNode.CachedNode22
