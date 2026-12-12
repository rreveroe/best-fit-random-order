import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7252 : block 7252 = true := by decide +kernel
private theorem block_7253 : block 7253 = true := by decide +kernel
private theorem block_7254 : block 7254 = true := by decide +kernel
private theorem block_7255 : block 7255 = true := by decide +kernel
private theorem block_7256 : block 7256 = true := by decide +kernel
private theorem block_7257 : block 7257 = true := by decide +kernel
private theorem block_7258 : block 7258 = true := by decide +kernel
private theorem block_7259 : block 7259 = true := by decide +kernel
private theorem block_7260 : block 7260 = true := by decide +kernel
private theorem block_7261 : block 7261 = true := by decide +kernel
private theorem block_7262 : block 7262 = true := by decide +kernel
private theorem block_7263 : block 7263 = true := by decide +kernel
private theorem block_7264 : block 7264 = true := by decide +kernel
private theorem block_7265 : block 7265 = true := by decide +kernel

theorem checked_S518 (b : ℕ) (hl : 7252 ≤ b) (hh : b < 7266) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7252 ∨ b = 7253 ∨ b = 7254 ∨ b = 7255 ∨ b = 7256 ∨ b = 7257 ∨ b = 7258 ∨ b = 7259 ∨ b = 7260 ∨ b = 7261 ∨ b = 7262 ∨ b = 7263 ∨ b = 7264 ∨ b = 7265 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7252
  · exact block_7253
  · exact block_7254
  · exact block_7255
  · exact block_7256
  · exact block_7257
  · exact block_7258
  · exact block_7259
  · exact block_7260
  · exact block_7261
  · exact block_7262
  · exact block_7263
  · exact block_7264
  · exact block_7265

end BFAsymptotic.ExactNode.CachedNode22
