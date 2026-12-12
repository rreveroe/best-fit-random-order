import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8302 : block 8302 = true := by decide +kernel
private theorem block_8303 : block 8303 = true := by decide +kernel
private theorem block_8304 : block 8304 = true := by decide +kernel
private theorem block_8305 : block 8305 = true := by decide +kernel
private theorem block_8306 : block 8306 = true := by decide +kernel
private theorem block_8307 : block 8307 = true := by decide +kernel
private theorem block_8308 : block 8308 = true := by decide +kernel
private theorem block_8309 : block 8309 = true := by decide +kernel
private theorem block_8310 : block 8310 = true := by decide +kernel
private theorem block_8311 : block 8311 = true := by decide +kernel
private theorem block_8312 : block 8312 = true := by decide +kernel
private theorem block_8313 : block 8313 = true := by decide +kernel
private theorem block_8314 : block 8314 = true := by decide +kernel
private theorem block_8315 : block 8315 = true := by decide +kernel

theorem checked_S593 (b : ℕ) (hl : 8302 ≤ b) (hh : b < 8316) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8302 ∨ b = 8303 ∨ b = 8304 ∨ b = 8305 ∨ b = 8306 ∨ b = 8307 ∨ b = 8308 ∨ b = 8309 ∨ b = 8310 ∨ b = 8311 ∨ b = 8312 ∨ b = 8313 ∨ b = 8314 ∨ b = 8315 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8302
  · exact block_8303
  · exact block_8304
  · exact block_8305
  · exact block_8306
  · exact block_8307
  · exact block_8308
  · exact block_8309
  · exact block_8310
  · exact block_8311
  · exact block_8312
  · exact block_8313
  · exact block_8314
  · exact block_8315

end BFAsymptotic.ExactNode.CachedNode22
