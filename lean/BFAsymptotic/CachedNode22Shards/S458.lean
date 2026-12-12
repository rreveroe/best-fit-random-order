import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6412 : block 6412 = true := by decide +kernel
private theorem block_6413 : block 6413 = true := by decide +kernel
private theorem block_6414 : block 6414 = true := by decide +kernel
private theorem block_6415 : block 6415 = true := by decide +kernel
private theorem block_6416 : block 6416 = true := by decide +kernel
private theorem block_6417 : block 6417 = true := by decide +kernel
private theorem block_6418 : block 6418 = true := by decide +kernel
private theorem block_6419 : block 6419 = true := by decide +kernel
private theorem block_6420 : block 6420 = true := by decide +kernel
private theorem block_6421 : block 6421 = true := by decide +kernel
private theorem block_6422 : block 6422 = true := by decide +kernel
private theorem block_6423 : block 6423 = true := by decide +kernel
private theorem block_6424 : block 6424 = true := by decide +kernel
private theorem block_6425 : block 6425 = true := by decide +kernel

theorem checked_S458 (b : ℕ) (hl : 6412 ≤ b) (hh : b < 6426) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6412 ∨ b = 6413 ∨ b = 6414 ∨ b = 6415 ∨ b = 6416 ∨ b = 6417 ∨ b = 6418 ∨ b = 6419 ∨ b = 6420 ∨ b = 6421 ∨ b = 6422 ∨ b = 6423 ∨ b = 6424 ∨ b = 6425 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6412
  · exact block_6413
  · exact block_6414
  · exact block_6415
  · exact block_6416
  · exact block_6417
  · exact block_6418
  · exact block_6419
  · exact block_6420
  · exact block_6421
  · exact block_6422
  · exact block_6423
  · exact block_6424
  · exact block_6425

end BFAsymptotic.ExactNode.CachedNode22
