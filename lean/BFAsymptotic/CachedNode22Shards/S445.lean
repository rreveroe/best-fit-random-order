import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6230 : block 6230 = true := by decide +kernel
private theorem block_6231 : block 6231 = true := by decide +kernel
private theorem block_6232 : block 6232 = true := by decide +kernel
private theorem block_6233 : block 6233 = true := by decide +kernel
private theorem block_6234 : block 6234 = true := by decide +kernel
private theorem block_6235 : block 6235 = true := by decide +kernel
private theorem block_6236 : block 6236 = true := by decide +kernel
private theorem block_6237 : block 6237 = true := by decide +kernel
private theorem block_6238 : block 6238 = true := by decide +kernel
private theorem block_6239 : block 6239 = true := by decide +kernel
private theorem block_6240 : block 6240 = true := by decide +kernel
private theorem block_6241 : block 6241 = true := by decide +kernel
private theorem block_6242 : block 6242 = true := by decide +kernel
private theorem block_6243 : block 6243 = true := by decide +kernel

theorem checked_S445 (b : ℕ) (hl : 6230 ≤ b) (hh : b < 6244) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6230 ∨ b = 6231 ∨ b = 6232 ∨ b = 6233 ∨ b = 6234 ∨ b = 6235 ∨ b = 6236 ∨ b = 6237 ∨ b = 6238 ∨ b = 6239 ∨ b = 6240 ∨ b = 6241 ∨ b = 6242 ∨ b = 6243 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6230
  · exact block_6231
  · exact block_6232
  · exact block_6233
  · exact block_6234
  · exact block_6235
  · exact block_6236
  · exact block_6237
  · exact block_6238
  · exact block_6239
  · exact block_6240
  · exact block_6241
  · exact block_6242
  · exact block_6243

end BFAsymptotic.ExactNode.CachedNode22
