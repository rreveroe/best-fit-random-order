import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3304 : block 3304 = true := by decide +kernel
private theorem block_3305 : block 3305 = true := by decide +kernel
private theorem block_3306 : block 3306 = true := by decide +kernel
private theorem block_3307 : block 3307 = true := by decide +kernel
private theorem block_3308 : block 3308 = true := by decide +kernel
private theorem block_3309 : block 3309 = true := by decide +kernel
private theorem block_3310 : block 3310 = true := by decide +kernel
private theorem block_3311 : block 3311 = true := by decide +kernel
private theorem block_3312 : block 3312 = true := by decide +kernel
private theorem block_3313 : block 3313 = true := by decide +kernel
private theorem block_3314 : block 3314 = true := by decide +kernel
private theorem block_3315 : block 3315 = true := by decide +kernel
private theorem block_3316 : block 3316 = true := by decide +kernel
private theorem block_3317 : block 3317 = true := by decide +kernel

theorem checked_S236 (b : ℕ) (hl : 3304 ≤ b) (hh : b < 3318) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3304 ∨ b = 3305 ∨ b = 3306 ∨ b = 3307 ∨ b = 3308 ∨ b = 3309 ∨ b = 3310 ∨ b = 3311 ∨ b = 3312 ∨ b = 3313 ∨ b = 3314 ∨ b = 3315 ∨ b = 3316 ∨ b = 3317 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3304
  · exact block_3305
  · exact block_3306
  · exact block_3307
  · exact block_3308
  · exact block_3309
  · exact block_3310
  · exact block_3311
  · exact block_3312
  · exact block_3313
  · exact block_3314
  · exact block_3315
  · exact block_3316
  · exact block_3317

end BFAsymptotic.ExactNode.CachedNode22
