import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9226 : block 9226 = true := by decide +kernel
private theorem block_9227 : block 9227 = true := by decide +kernel
private theorem block_9228 : block 9228 = true := by decide +kernel
private theorem block_9229 : block 9229 = true := by decide +kernel
private theorem block_9230 : block 9230 = true := by decide +kernel
private theorem block_9231 : block 9231 = true := by decide +kernel
private theorem block_9232 : block 9232 = true := by decide +kernel
private theorem block_9233 : block 9233 = true := by decide +kernel
private theorem block_9234 : block 9234 = true := by decide +kernel
private theorem block_9235 : block 9235 = true := by decide +kernel
private theorem block_9236 : block 9236 = true := by decide +kernel
private theorem block_9237 : block 9237 = true := by decide +kernel
private theorem block_9238 : block 9238 = true := by decide +kernel
private theorem block_9239 : block 9239 = true := by decide +kernel

theorem checked_S659 (b : ℕ) (hl : 9226 ≤ b) (hh : b < 9240) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9226 ∨ b = 9227 ∨ b = 9228 ∨ b = 9229 ∨ b = 9230 ∨ b = 9231 ∨ b = 9232 ∨ b = 9233 ∨ b = 9234 ∨ b = 9235 ∨ b = 9236 ∨ b = 9237 ∨ b = 9238 ∨ b = 9239 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9226
  · exact block_9227
  · exact block_9228
  · exact block_9229
  · exact block_9230
  · exact block_9231
  · exact block_9232
  · exact block_9233
  · exact block_9234
  · exact block_9235
  · exact block_9236
  · exact block_9237
  · exact block_9238
  · exact block_9239

end BFAsymptotic.ExactNode.CachedNode22
