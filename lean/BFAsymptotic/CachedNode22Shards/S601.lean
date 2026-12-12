import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8414 : block 8414 = true := by decide +kernel
private theorem block_8415 : block 8415 = true := by decide +kernel
private theorem block_8416 : block 8416 = true := by decide +kernel
private theorem block_8417 : block 8417 = true := by decide +kernel
private theorem block_8418 : block 8418 = true := by decide +kernel
private theorem block_8419 : block 8419 = true := by decide +kernel
private theorem block_8420 : block 8420 = true := by decide +kernel
private theorem block_8421 : block 8421 = true := by decide +kernel
private theorem block_8422 : block 8422 = true := by decide +kernel
private theorem block_8423 : block 8423 = true := by decide +kernel
private theorem block_8424 : block 8424 = true := by decide +kernel
private theorem block_8425 : block 8425 = true := by decide +kernel
private theorem block_8426 : block 8426 = true := by decide +kernel
private theorem block_8427 : block 8427 = true := by decide +kernel

theorem checked_S601 (b : ℕ) (hl : 8414 ≤ b) (hh : b < 8428) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8414 ∨ b = 8415 ∨ b = 8416 ∨ b = 8417 ∨ b = 8418 ∨ b = 8419 ∨ b = 8420 ∨ b = 8421 ∨ b = 8422 ∨ b = 8423 ∨ b = 8424 ∨ b = 8425 ∨ b = 8426 ∨ b = 8427 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8414
  · exact block_8415
  · exact block_8416
  · exact block_8417
  · exact block_8418
  · exact block_8419
  · exact block_8420
  · exact block_8421
  · exact block_8422
  · exact block_8423
  · exact block_8424
  · exact block_8425
  · exact block_8426
  · exact block_8427

end BFAsymptotic.ExactNode.CachedNode22
