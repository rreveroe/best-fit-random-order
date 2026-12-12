import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5502 : block 5502 = true := by decide +kernel
private theorem block_5503 : block 5503 = true := by decide +kernel
private theorem block_5504 : block 5504 = true := by decide +kernel
private theorem block_5505 : block 5505 = true := by decide +kernel
private theorem block_5506 : block 5506 = true := by decide +kernel
private theorem block_5507 : block 5507 = true := by decide +kernel
private theorem block_5508 : block 5508 = true := by decide +kernel
private theorem block_5509 : block 5509 = true := by decide +kernel
private theorem block_5510 : block 5510 = true := by decide +kernel
private theorem block_5511 : block 5511 = true := by decide +kernel
private theorem block_5512 : block 5512 = true := by decide +kernel
private theorem block_5513 : block 5513 = true := by decide +kernel
private theorem block_5514 : block 5514 = true := by decide +kernel
private theorem block_5515 : block 5515 = true := by decide +kernel

theorem checked_S393 (b : ℕ) (hl : 5502 ≤ b) (hh : b < 5516) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5502 ∨ b = 5503 ∨ b = 5504 ∨ b = 5505 ∨ b = 5506 ∨ b = 5507 ∨ b = 5508 ∨ b = 5509 ∨ b = 5510 ∨ b = 5511 ∨ b = 5512 ∨ b = 5513 ∨ b = 5514 ∨ b = 5515 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5502
  · exact block_5503
  · exact block_5504
  · exact block_5505
  · exact block_5506
  · exact block_5507
  · exact block_5508
  · exact block_5509
  · exact block_5510
  · exact block_5511
  · exact block_5512
  · exact block_5513
  · exact block_5514
  · exact block_5515

end BFAsymptotic.ExactNode.CachedNode22
