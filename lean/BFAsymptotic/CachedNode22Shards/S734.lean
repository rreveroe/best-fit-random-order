import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10276 : block 10276 = true := by decide +kernel
private theorem block_10277 : block 10277 = true := by decide +kernel
private theorem block_10278 : block 10278 = true := by decide +kernel
private theorem block_10279 : block 10279 = true := by decide +kernel
private theorem block_10280 : block 10280 = true := by decide +kernel
private theorem block_10281 : block 10281 = true := by decide +kernel
private theorem block_10282 : block 10282 = true := by decide +kernel
private theorem block_10283 : block 10283 = true := by decide +kernel
private theorem block_10284 : block 10284 = true := by decide +kernel
private theorem block_10285 : block 10285 = true := by decide +kernel
private theorem block_10286 : block 10286 = true := by decide +kernel
private theorem block_10287 : block 10287 = true := by decide +kernel
private theorem block_10288 : block 10288 = true := by decide +kernel
private theorem block_10289 : block 10289 = true := by decide +kernel

theorem checked_S734 (b : ℕ) (hl : 10276 ≤ b) (hh : b < 10290) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10276 ∨ b = 10277 ∨ b = 10278 ∨ b = 10279 ∨ b = 10280 ∨ b = 10281 ∨ b = 10282 ∨ b = 10283 ∨ b = 10284 ∨ b = 10285 ∨ b = 10286 ∨ b = 10287 ∨ b = 10288 ∨ b = 10289 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10276
  · exact block_10277
  · exact block_10278
  · exact block_10279
  · exact block_10280
  · exact block_10281
  · exact block_10282
  · exact block_10283
  · exact block_10284
  · exact block_10285
  · exact block_10286
  · exact block_10287
  · exact block_10288
  · exact block_10289

end BFAsymptotic.ExactNode.CachedNode22
