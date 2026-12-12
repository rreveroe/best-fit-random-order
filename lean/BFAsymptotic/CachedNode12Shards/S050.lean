import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_500 : block 500 = true := by decide +kernel
private theorem block_501 : block 501 = true := by decide +kernel
private theorem block_502 : block 502 = true := by decide +kernel
private theorem block_503 : block 503 = true := by decide +kernel
private theorem block_504 : block 504 = true := by decide +kernel
private theorem block_505 : block 505 = true := by decide +kernel
private theorem block_506 : block 506 = true := by decide +kernel
private theorem block_507 : block 507 = true := by decide +kernel
private theorem block_508 : block 508 = true := by decide +kernel
private theorem block_509 : block 509 = true := by decide +kernel

theorem checked_S050 (b : ℕ) (hl : 500 ≤ b) (hh : b < 510) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 500 ∨ b = 501 ∨ b = 502 ∨ b = 503 ∨ b = 504 ∨ b = 505 ∨ b = 506 ∨ b = 507 ∨ b = 508 ∨ b = 509 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_500
  · exact block_501
  · exact block_502
  · exact block_503
  · exact block_504
  · exact block_505
  · exact block_506
  · exact block_507
  · exact block_508
  · exact block_509

end BFAsymptotic.ExactNode.CachedNode12
