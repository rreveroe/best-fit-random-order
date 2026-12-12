import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10304 : block 10304 = true := by decide +kernel
private theorem block_10305 : block 10305 = true := by decide +kernel
private theorem block_10306 : block 10306 = true := by decide +kernel
private theorem block_10307 : block 10307 = true := by decide +kernel
private theorem block_10308 : block 10308 = true := by decide +kernel
private theorem block_10309 : block 10309 = true := by decide +kernel
private theorem block_10310 : block 10310 = true := by decide +kernel
private theorem block_10311 : block 10311 = true := by decide +kernel
private theorem block_10312 : block 10312 = true := by decide +kernel
private theorem block_10313 : block 10313 = true := by decide +kernel
private theorem block_10314 : block 10314 = true := by decide +kernel
private theorem block_10315 : block 10315 = true := by decide +kernel
private theorem block_10316 : block 10316 = true := by decide +kernel
private theorem block_10317 : block 10317 = true := by decide +kernel

theorem checked_S736 (b : ℕ) (hl : 10304 ≤ b) (hh : b < 10318) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10304 ∨ b = 10305 ∨ b = 10306 ∨ b = 10307 ∨ b = 10308 ∨ b = 10309 ∨ b = 10310 ∨ b = 10311 ∨ b = 10312 ∨ b = 10313 ∨ b = 10314 ∨ b = 10315 ∨ b = 10316 ∨ b = 10317 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10304
  · exact block_10305
  · exact block_10306
  · exact block_10307
  · exact block_10308
  · exact block_10309
  · exact block_10310
  · exact block_10311
  · exact block_10312
  · exact block_10313
  · exact block_10314
  · exact block_10315
  · exact block_10316
  · exact block_10317

end BFAsymptotic.ExactNode.CachedNode22
