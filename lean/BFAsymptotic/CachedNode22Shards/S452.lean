import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6328 : block 6328 = true := by decide +kernel
private theorem block_6329 : block 6329 = true := by decide +kernel
private theorem block_6330 : block 6330 = true := by decide +kernel
private theorem block_6331 : block 6331 = true := by decide +kernel
private theorem block_6332 : block 6332 = true := by decide +kernel
private theorem block_6333 : block 6333 = true := by decide +kernel
private theorem block_6334 : block 6334 = true := by decide +kernel
private theorem block_6335 : block 6335 = true := by decide +kernel
private theorem block_6336 : block 6336 = true := by decide +kernel
private theorem block_6337 : block 6337 = true := by decide +kernel
private theorem block_6338 : block 6338 = true := by decide +kernel
private theorem block_6339 : block 6339 = true := by decide +kernel
private theorem block_6340 : block 6340 = true := by decide +kernel
private theorem block_6341 : block 6341 = true := by decide +kernel

theorem checked_S452 (b : ℕ) (hl : 6328 ≤ b) (hh : b < 6342) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6328 ∨ b = 6329 ∨ b = 6330 ∨ b = 6331 ∨ b = 6332 ∨ b = 6333 ∨ b = 6334 ∨ b = 6335 ∨ b = 6336 ∨ b = 6337 ∨ b = 6338 ∨ b = 6339 ∨ b = 6340 ∨ b = 6341 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6328
  · exact block_6329
  · exact block_6330
  · exact block_6331
  · exact block_6332
  · exact block_6333
  · exact block_6334
  · exact block_6335
  · exact block_6336
  · exact block_6337
  · exact block_6338
  · exact block_6339
  · exact block_6340
  · exact block_6341

end BFAsymptotic.ExactNode.CachedNode22
