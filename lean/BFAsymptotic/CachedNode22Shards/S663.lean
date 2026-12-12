import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9282 : block 9282 = true := by decide +kernel
private theorem block_9283 : block 9283 = true := by decide +kernel
private theorem block_9284 : block 9284 = true := by decide +kernel
private theorem block_9285 : block 9285 = true := by decide +kernel
private theorem block_9286 : block 9286 = true := by decide +kernel
private theorem block_9287 : block 9287 = true := by decide +kernel
private theorem block_9288 : block 9288 = true := by decide +kernel
private theorem block_9289 : block 9289 = true := by decide +kernel
private theorem block_9290 : block 9290 = true := by decide +kernel
private theorem block_9291 : block 9291 = true := by decide +kernel
private theorem block_9292 : block 9292 = true := by decide +kernel
private theorem block_9293 : block 9293 = true := by decide +kernel
private theorem block_9294 : block 9294 = true := by decide +kernel
private theorem block_9295 : block 9295 = true := by decide +kernel

theorem checked_S663 (b : ℕ) (hl : 9282 ≤ b) (hh : b < 9296) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9282 ∨ b = 9283 ∨ b = 9284 ∨ b = 9285 ∨ b = 9286 ∨ b = 9287 ∨ b = 9288 ∨ b = 9289 ∨ b = 9290 ∨ b = 9291 ∨ b = 9292 ∨ b = 9293 ∨ b = 9294 ∨ b = 9295 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9282
  · exact block_9283
  · exact block_9284
  · exact block_9285
  · exact block_9286
  · exact block_9287
  · exact block_9288
  · exact block_9289
  · exact block_9290
  · exact block_9291
  · exact block_9292
  · exact block_9293
  · exact block_9294
  · exact block_9295

end BFAsymptotic.ExactNode.CachedNode22
