import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8260 : block 8260 = true := by decide +kernel
private theorem block_8261 : block 8261 = true := by decide +kernel
private theorem block_8262 : block 8262 = true := by decide +kernel
private theorem block_8263 : block 8263 = true := by decide +kernel
private theorem block_8264 : block 8264 = true := by decide +kernel
private theorem block_8265 : block 8265 = true := by decide +kernel
private theorem block_8266 : block 8266 = true := by decide +kernel
private theorem block_8267 : block 8267 = true := by decide +kernel
private theorem block_8268 : block 8268 = true := by decide +kernel
private theorem block_8269 : block 8269 = true := by decide +kernel
private theorem block_8270 : block 8270 = true := by decide +kernel
private theorem block_8271 : block 8271 = true := by decide +kernel
private theorem block_8272 : block 8272 = true := by decide +kernel
private theorem block_8273 : block 8273 = true := by decide +kernel

theorem checked_S590 (b : ℕ) (hl : 8260 ≤ b) (hh : b < 8274) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8260 ∨ b = 8261 ∨ b = 8262 ∨ b = 8263 ∨ b = 8264 ∨ b = 8265 ∨ b = 8266 ∨ b = 8267 ∨ b = 8268 ∨ b = 8269 ∨ b = 8270 ∨ b = 8271 ∨ b = 8272 ∨ b = 8273 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8260
  · exact block_8261
  · exact block_8262
  · exact block_8263
  · exact block_8264
  · exact block_8265
  · exact block_8266
  · exact block_8267
  · exact block_8268
  · exact block_8269
  · exact block_8270
  · exact block_8271
  · exact block_8272
  · exact block_8273

end BFAsymptotic.ExactNode.CachedNode22
