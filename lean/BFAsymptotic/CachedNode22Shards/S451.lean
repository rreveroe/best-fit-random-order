import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6314 : block 6314 = true := by decide +kernel
private theorem block_6315 : block 6315 = true := by decide +kernel
private theorem block_6316 : block 6316 = true := by decide +kernel
private theorem block_6317 : block 6317 = true := by decide +kernel
private theorem block_6318 : block 6318 = true := by decide +kernel
private theorem block_6319 : block 6319 = true := by decide +kernel
private theorem block_6320 : block 6320 = true := by decide +kernel
private theorem block_6321 : block 6321 = true := by decide +kernel
private theorem block_6322 : block 6322 = true := by decide +kernel
private theorem block_6323 : block 6323 = true := by decide +kernel
private theorem block_6324 : block 6324 = true := by decide +kernel
private theorem block_6325 : block 6325 = true := by decide +kernel
private theorem block_6326 : block 6326 = true := by decide +kernel
private theorem block_6327 : block 6327 = true := by decide +kernel

theorem checked_S451 (b : ℕ) (hl : 6314 ≤ b) (hh : b < 6328) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6314 ∨ b = 6315 ∨ b = 6316 ∨ b = 6317 ∨ b = 6318 ∨ b = 6319 ∨ b = 6320 ∨ b = 6321 ∨ b = 6322 ∨ b = 6323 ∨ b = 6324 ∨ b = 6325 ∨ b = 6326 ∨ b = 6327 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6314
  · exact block_6315
  · exact block_6316
  · exact block_6317
  · exact block_6318
  · exact block_6319
  · exact block_6320
  · exact block_6321
  · exact block_6322
  · exact block_6323
  · exact block_6324
  · exact block_6325
  · exact block_6326
  · exact block_6327

end BFAsymptotic.ExactNode.CachedNode22
