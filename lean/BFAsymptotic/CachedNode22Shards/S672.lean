import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9408 : block 9408 = true := by decide +kernel
private theorem block_9409 : block 9409 = true := by decide +kernel
private theorem block_9410 : block 9410 = true := by decide +kernel
private theorem block_9411 : block 9411 = true := by decide +kernel
private theorem block_9412 : block 9412 = true := by decide +kernel
private theorem block_9413 : block 9413 = true := by decide +kernel
private theorem block_9414 : block 9414 = true := by decide +kernel
private theorem block_9415 : block 9415 = true := by decide +kernel
private theorem block_9416 : block 9416 = true := by decide +kernel
private theorem block_9417 : block 9417 = true := by decide +kernel
private theorem block_9418 : block 9418 = true := by decide +kernel
private theorem block_9419 : block 9419 = true := by decide +kernel
private theorem block_9420 : block 9420 = true := by decide +kernel
private theorem block_9421 : block 9421 = true := by decide +kernel

theorem checked_S672 (b : ℕ) (hl : 9408 ≤ b) (hh : b < 9422) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9408 ∨ b = 9409 ∨ b = 9410 ∨ b = 9411 ∨ b = 9412 ∨ b = 9413 ∨ b = 9414 ∨ b = 9415 ∨ b = 9416 ∨ b = 9417 ∨ b = 9418 ∨ b = 9419 ∨ b = 9420 ∨ b = 9421 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9408
  · exact block_9409
  · exact block_9410
  · exact block_9411
  · exact block_9412
  · exact block_9413
  · exact block_9414
  · exact block_9415
  · exact block_9416
  · exact block_9417
  · exact block_9418
  · exact block_9419
  · exact block_9420
  · exact block_9421

end BFAsymptotic.ExactNode.CachedNode22
