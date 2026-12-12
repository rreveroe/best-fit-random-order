import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1413 : block 1413 = true := by decide +kernel
private theorem block_1414 : block 1414 = true := by decide +kernel
private theorem block_1415 : block 1415 = true := by decide +kernel
private theorem block_1416 : block 1416 = true := by decide +kernel
private theorem block_1417 : block 1417 = true := by decide +kernel
private theorem block_1418 : block 1418 = true := by decide +kernel
private theorem block_1419 : block 1419 = true := by decide +kernel
private theorem block_1420 : block 1420 = true := by decide +kernel
private theorem block_1421 : block 1421 = true := by decide +kernel

theorem checked_S157 (b : ℕ) (hl : 1413 ≤ b) (hh : b < 1422) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1413 ∨ b = 1414 ∨ b = 1415 ∨ b = 1416 ∨ b = 1417 ∨ b = 1418 ∨ b = 1419 ∨ b = 1420 ∨ b = 1421 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1413
  · exact block_1414
  · exact block_1415
  · exact block_1416
  · exact block_1417
  · exact block_1418
  · exact block_1419
  · exact block_1420
  · exact block_1421

end BFAsymptotic.ExactNode.CachedNode16
