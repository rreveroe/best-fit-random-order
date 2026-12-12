import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9212 : block 9212 = true := by decide +kernel
private theorem block_9213 : block 9213 = true := by decide +kernel
private theorem block_9214 : block 9214 = true := by decide +kernel
private theorem block_9215 : block 9215 = true := by decide +kernel
private theorem block_9216 : block 9216 = true := by decide +kernel
private theorem block_9217 : block 9217 = true := by decide +kernel
private theorem block_9218 : block 9218 = true := by decide +kernel
private theorem block_9219 : block 9219 = true := by decide +kernel
private theorem block_9220 : block 9220 = true := by decide +kernel
private theorem block_9221 : block 9221 = true := by decide +kernel
private theorem block_9222 : block 9222 = true := by decide +kernel
private theorem block_9223 : block 9223 = true := by decide +kernel
private theorem block_9224 : block 9224 = true := by decide +kernel
private theorem block_9225 : block 9225 = true := by decide +kernel

theorem checked_S658 (b : ℕ) (hl : 9212 ≤ b) (hh : b < 9226) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9212 ∨ b = 9213 ∨ b = 9214 ∨ b = 9215 ∨ b = 9216 ∨ b = 9217 ∨ b = 9218 ∨ b = 9219 ∨ b = 9220 ∨ b = 9221 ∨ b = 9222 ∨ b = 9223 ∨ b = 9224 ∨ b = 9225 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9212
  · exact block_9213
  · exact block_9214
  · exact block_9215
  · exact block_9216
  · exact block_9217
  · exact block_9218
  · exact block_9219
  · exact block_9220
  · exact block_9221
  · exact block_9222
  · exact block_9223
  · exact block_9224
  · exact block_9225

end BFAsymptotic.ExactNode.CachedNode22
