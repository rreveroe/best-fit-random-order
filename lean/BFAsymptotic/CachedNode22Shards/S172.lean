import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2408 : block 2408 = true := by decide +kernel
private theorem block_2409 : block 2409 = true := by decide +kernel
private theorem block_2410 : block 2410 = true := by decide +kernel
private theorem block_2411 : block 2411 = true := by decide +kernel
private theorem block_2412 : block 2412 = true := by decide +kernel
private theorem block_2413 : block 2413 = true := by decide +kernel
private theorem block_2414 : block 2414 = true := by decide +kernel
private theorem block_2415 : block 2415 = true := by decide +kernel
private theorem block_2416 : block 2416 = true := by decide +kernel
private theorem block_2417 : block 2417 = true := by decide +kernel
private theorem block_2418 : block 2418 = true := by decide +kernel
private theorem block_2419 : block 2419 = true := by decide +kernel
private theorem block_2420 : block 2420 = true := by decide +kernel
private theorem block_2421 : block 2421 = true := by decide +kernel

theorem checked_S172 (b : ℕ) (hl : 2408 ≤ b) (hh : b < 2422) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2408 ∨ b = 2409 ∨ b = 2410 ∨ b = 2411 ∨ b = 2412 ∨ b = 2413 ∨ b = 2414 ∨ b = 2415 ∨ b = 2416 ∨ b = 2417 ∨ b = 2418 ∨ b = 2419 ∨ b = 2420 ∨ b = 2421 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2408
  · exact block_2409
  · exact block_2410
  · exact block_2411
  · exact block_2412
  · exact block_2413
  · exact block_2414
  · exact block_2415
  · exact block_2416
  · exact block_2417
  · exact block_2418
  · exact block_2419
  · exact block_2420
  · exact block_2421

end BFAsymptotic.ExactNode.CachedNode22
