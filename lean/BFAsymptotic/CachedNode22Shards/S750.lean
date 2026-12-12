import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10500 : block 10500 = true := by decide +kernel
private theorem block_10501 : block 10501 = true := by decide +kernel
private theorem block_10502 : block 10502 = true := by decide +kernel
private theorem block_10503 : block 10503 = true := by decide +kernel
private theorem block_10504 : block 10504 = true := by decide +kernel
private theorem block_10505 : block 10505 = true := by decide +kernel
private theorem block_10506 : block 10506 = true := by decide +kernel
private theorem block_10507 : block 10507 = true := by decide +kernel
private theorem block_10508 : block 10508 = true := by decide +kernel
private theorem block_10509 : block 10509 = true := by decide +kernel
private theorem block_10510 : block 10510 = true := by decide +kernel
private theorem block_10511 : block 10511 = true := by decide +kernel
private theorem block_10512 : block 10512 = true := by decide +kernel
private theorem block_10513 : block 10513 = true := by decide +kernel

theorem checked_S750 (b : ℕ) (hl : 10500 ≤ b) (hh : b < 10514) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10500 ∨ b = 10501 ∨ b = 10502 ∨ b = 10503 ∨ b = 10504 ∨ b = 10505 ∨ b = 10506 ∨ b = 10507 ∨ b = 10508 ∨ b = 10509 ∨ b = 10510 ∨ b = 10511 ∨ b = 10512 ∨ b = 10513 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10500
  · exact block_10501
  · exact block_10502
  · exact block_10503
  · exact block_10504
  · exact block_10505
  · exact block_10506
  · exact block_10507
  · exact block_10508
  · exact block_10509
  · exact block_10510
  · exact block_10511
  · exact block_10512
  · exact block_10513

end BFAsymptotic.ExactNode.CachedNode22
