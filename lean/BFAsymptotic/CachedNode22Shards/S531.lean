import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7434 : block 7434 = true := by decide +kernel
private theorem block_7435 : block 7435 = true := by decide +kernel
private theorem block_7436 : block 7436 = true := by decide +kernel
private theorem block_7437 : block 7437 = true := by decide +kernel
private theorem block_7438 : block 7438 = true := by decide +kernel
private theorem block_7439 : block 7439 = true := by decide +kernel
private theorem block_7440 : block 7440 = true := by decide +kernel
private theorem block_7441 : block 7441 = true := by decide +kernel
private theorem block_7442 : block 7442 = true := by decide +kernel
private theorem block_7443 : block 7443 = true := by decide +kernel
private theorem block_7444 : block 7444 = true := by decide +kernel
private theorem block_7445 : block 7445 = true := by decide +kernel
private theorem block_7446 : block 7446 = true := by decide +kernel
private theorem block_7447 : block 7447 = true := by decide +kernel

theorem checked_S531 (b : ℕ) (hl : 7434 ≤ b) (hh : b < 7448) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7434 ∨ b = 7435 ∨ b = 7436 ∨ b = 7437 ∨ b = 7438 ∨ b = 7439 ∨ b = 7440 ∨ b = 7441 ∨ b = 7442 ∨ b = 7443 ∨ b = 7444 ∨ b = 7445 ∨ b = 7446 ∨ b = 7447 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7434
  · exact block_7435
  · exact block_7436
  · exact block_7437
  · exact block_7438
  · exact block_7439
  · exact block_7440
  · exact block_7441
  · exact block_7442
  · exact block_7443
  · exact block_7444
  · exact block_7445
  · exact block_7446
  · exact block_7447

end BFAsymptotic.ExactNode.CachedNode22
