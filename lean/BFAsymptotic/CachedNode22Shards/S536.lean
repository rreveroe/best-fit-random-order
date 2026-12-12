import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7504 : block 7504 = true := by decide +kernel
private theorem block_7505 : block 7505 = true := by decide +kernel
private theorem block_7506 : block 7506 = true := by decide +kernel
private theorem block_7507 : block 7507 = true := by decide +kernel
private theorem block_7508 : block 7508 = true := by decide +kernel
private theorem block_7509 : block 7509 = true := by decide +kernel
private theorem block_7510 : block 7510 = true := by decide +kernel
private theorem block_7511 : block 7511 = true := by decide +kernel
private theorem block_7512 : block 7512 = true := by decide +kernel
private theorem block_7513 : block 7513 = true := by decide +kernel
private theorem block_7514 : block 7514 = true := by decide +kernel
private theorem block_7515 : block 7515 = true := by decide +kernel
private theorem block_7516 : block 7516 = true := by decide +kernel
private theorem block_7517 : block 7517 = true := by decide +kernel

theorem checked_S536 (b : ℕ) (hl : 7504 ≤ b) (hh : b < 7518) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7504 ∨ b = 7505 ∨ b = 7506 ∨ b = 7507 ∨ b = 7508 ∨ b = 7509 ∨ b = 7510 ∨ b = 7511 ∨ b = 7512 ∨ b = 7513 ∨ b = 7514 ∨ b = 7515 ∨ b = 7516 ∨ b = 7517 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7504
  · exact block_7505
  · exact block_7506
  · exact block_7507
  · exact block_7508
  · exact block_7509
  · exact block_7510
  · exact block_7511
  · exact block_7512
  · exact block_7513
  · exact block_7514
  · exact block_7515
  · exact block_7516
  · exact block_7517

end BFAsymptotic.ExactNode.CachedNode22
