import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7294 : block 7294 = true := by decide +kernel
private theorem block_7295 : block 7295 = true := by decide +kernel
private theorem block_7296 : block 7296 = true := by decide +kernel
private theorem block_7297 : block 7297 = true := by decide +kernel
private theorem block_7298 : block 7298 = true := by decide +kernel
private theorem block_7299 : block 7299 = true := by decide +kernel
private theorem block_7300 : block 7300 = true := by decide +kernel
private theorem block_7301 : block 7301 = true := by decide +kernel
private theorem block_7302 : block 7302 = true := by decide +kernel
private theorem block_7303 : block 7303 = true := by decide +kernel
private theorem block_7304 : block 7304 = true := by decide +kernel
private theorem block_7305 : block 7305 = true := by decide +kernel
private theorem block_7306 : block 7306 = true := by decide +kernel
private theorem block_7307 : block 7307 = true := by decide +kernel

theorem checked_S521 (b : ℕ) (hl : 7294 ≤ b) (hh : b < 7308) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7294 ∨ b = 7295 ∨ b = 7296 ∨ b = 7297 ∨ b = 7298 ∨ b = 7299 ∨ b = 7300 ∨ b = 7301 ∨ b = 7302 ∨ b = 7303 ∨ b = 7304 ∨ b = 7305 ∨ b = 7306 ∨ b = 7307 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7294
  · exact block_7295
  · exact block_7296
  · exact block_7297
  · exact block_7298
  · exact block_7299
  · exact block_7300
  · exact block_7301
  · exact block_7302
  · exact block_7303
  · exact block_7304
  · exact block_7305
  · exact block_7306
  · exact block_7307

end BFAsymptotic.ExactNode.CachedNode22
