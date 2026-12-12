import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8358 : block 8358 = true := by decide +kernel
private theorem block_8359 : block 8359 = true := by decide +kernel
private theorem block_8360 : block 8360 = true := by decide +kernel
private theorem block_8361 : block 8361 = true := by decide +kernel
private theorem block_8362 : block 8362 = true := by decide +kernel
private theorem block_8363 : block 8363 = true := by decide +kernel
private theorem block_8364 : block 8364 = true := by decide +kernel
private theorem block_8365 : block 8365 = true := by decide +kernel
private theorem block_8366 : block 8366 = true := by decide +kernel
private theorem block_8367 : block 8367 = true := by decide +kernel
private theorem block_8368 : block 8368 = true := by decide +kernel
private theorem block_8369 : block 8369 = true := by decide +kernel
private theorem block_8370 : block 8370 = true := by decide +kernel
private theorem block_8371 : block 8371 = true := by decide +kernel

theorem checked_S597 (b : ℕ) (hl : 8358 ≤ b) (hh : b < 8372) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8358 ∨ b = 8359 ∨ b = 8360 ∨ b = 8361 ∨ b = 8362 ∨ b = 8363 ∨ b = 8364 ∨ b = 8365 ∨ b = 8366 ∨ b = 8367 ∨ b = 8368 ∨ b = 8369 ∨ b = 8370 ∨ b = 8371 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8358
  · exact block_8359
  · exact block_8360
  · exact block_8361
  · exact block_8362
  · exact block_8363
  · exact block_8364
  · exact block_8365
  · exact block_8366
  · exact block_8367
  · exact block_8368
  · exact block_8369
  · exact block_8370
  · exact block_8371

end BFAsymptotic.ExactNode.CachedNode22
