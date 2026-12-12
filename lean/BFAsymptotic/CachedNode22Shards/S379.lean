import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5306 : block 5306 = true := by decide +kernel
private theorem block_5307 : block 5307 = true := by decide +kernel
private theorem block_5308 : block 5308 = true := by decide +kernel
private theorem block_5309 : block 5309 = true := by decide +kernel
private theorem block_5310 : block 5310 = true := by decide +kernel
private theorem block_5311 : block 5311 = true := by decide +kernel
private theorem block_5312 : block 5312 = true := by decide +kernel
private theorem block_5313 : block 5313 = true := by decide +kernel
private theorem block_5314 : block 5314 = true := by decide +kernel
private theorem block_5315 : block 5315 = true := by decide +kernel
private theorem block_5316 : block 5316 = true := by decide +kernel
private theorem block_5317 : block 5317 = true := by decide +kernel
private theorem block_5318 : block 5318 = true := by decide +kernel
private theorem block_5319 : block 5319 = true := by decide +kernel

theorem checked_S379 (b : ℕ) (hl : 5306 ≤ b) (hh : b < 5320) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5306 ∨ b = 5307 ∨ b = 5308 ∨ b = 5309 ∨ b = 5310 ∨ b = 5311 ∨ b = 5312 ∨ b = 5313 ∨ b = 5314 ∨ b = 5315 ∨ b = 5316 ∨ b = 5317 ∨ b = 5318 ∨ b = 5319 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5306
  · exact block_5307
  · exact block_5308
  · exact block_5309
  · exact block_5310
  · exact block_5311
  · exact block_5312
  · exact block_5313
  · exact block_5314
  · exact block_5315
  · exact block_5316
  · exact block_5317
  · exact block_5318
  · exact block_5319

end BFAsymptotic.ExactNode.CachedNode22
