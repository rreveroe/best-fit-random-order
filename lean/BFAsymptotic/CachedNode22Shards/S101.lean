import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1414 : block 1414 = true := by decide +kernel
private theorem block_1415 : block 1415 = true := by decide +kernel
private theorem block_1416 : block 1416 = true := by decide +kernel
private theorem block_1417 : block 1417 = true := by decide +kernel
private theorem block_1418 : block 1418 = true := by decide +kernel
private theorem block_1419 : block 1419 = true := by decide +kernel
private theorem block_1420 : block 1420 = true := by decide +kernel
private theorem block_1421 : block 1421 = true := by decide +kernel
private theorem block_1422 : block 1422 = true := by decide +kernel
private theorem block_1423 : block 1423 = true := by decide +kernel
private theorem block_1424 : block 1424 = true := by decide +kernel
private theorem block_1425 : block 1425 = true := by decide +kernel
private theorem block_1426 : block 1426 = true := by decide +kernel
private theorem block_1427 : block 1427 = true := by decide +kernel

theorem checked_S101 (b : ℕ) (hl : 1414 ≤ b) (hh : b < 1428) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1414 ∨ b = 1415 ∨ b = 1416 ∨ b = 1417 ∨ b = 1418 ∨ b = 1419 ∨ b = 1420 ∨ b = 1421 ∨ b = 1422 ∨ b = 1423 ∨ b = 1424 ∨ b = 1425 ∨ b = 1426 ∨ b = 1427 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1414
  · exact block_1415
  · exact block_1416
  · exact block_1417
  · exact block_1418
  · exact block_1419
  · exact block_1420
  · exact block_1421
  · exact block_1422
  · exact block_1423
  · exact block_1424
  · exact block_1425
  · exact block_1426
  · exact block_1427

end BFAsymptotic.ExactNode.CachedNode22
