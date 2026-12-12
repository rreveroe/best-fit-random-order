import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8344 : block 8344 = true := by decide +kernel
private theorem block_8345 : block 8345 = true := by decide +kernel
private theorem block_8346 : block 8346 = true := by decide +kernel
private theorem block_8347 : block 8347 = true := by decide +kernel
private theorem block_8348 : block 8348 = true := by decide +kernel
private theorem block_8349 : block 8349 = true := by decide +kernel
private theorem block_8350 : block 8350 = true := by decide +kernel
private theorem block_8351 : block 8351 = true := by decide +kernel
private theorem block_8352 : block 8352 = true := by decide +kernel
private theorem block_8353 : block 8353 = true := by decide +kernel
private theorem block_8354 : block 8354 = true := by decide +kernel
private theorem block_8355 : block 8355 = true := by decide +kernel
private theorem block_8356 : block 8356 = true := by decide +kernel
private theorem block_8357 : block 8357 = true := by decide +kernel

theorem checked_S596 (b : ℕ) (hl : 8344 ≤ b) (hh : b < 8358) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8344 ∨ b = 8345 ∨ b = 8346 ∨ b = 8347 ∨ b = 8348 ∨ b = 8349 ∨ b = 8350 ∨ b = 8351 ∨ b = 8352 ∨ b = 8353 ∨ b = 8354 ∨ b = 8355 ∨ b = 8356 ∨ b = 8357 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8344
  · exact block_8345
  · exact block_8346
  · exact block_8347
  · exact block_8348
  · exact block_8349
  · exact block_8350
  · exact block_8351
  · exact block_8352
  · exact block_8353
  · exact block_8354
  · exact block_8355
  · exact block_8356
  · exact block_8357

end BFAsymptotic.ExactNode.CachedNode22
