import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5320 : block 5320 = true := by decide +kernel
private theorem block_5321 : block 5321 = true := by decide +kernel
private theorem block_5322 : block 5322 = true := by decide +kernel
private theorem block_5323 : block 5323 = true := by decide +kernel
private theorem block_5324 : block 5324 = true := by decide +kernel
private theorem block_5325 : block 5325 = true := by decide +kernel
private theorem block_5326 : block 5326 = true := by decide +kernel
private theorem block_5327 : block 5327 = true := by decide +kernel
private theorem block_5328 : block 5328 = true := by decide +kernel
private theorem block_5329 : block 5329 = true := by decide +kernel
private theorem block_5330 : block 5330 = true := by decide +kernel
private theorem block_5331 : block 5331 = true := by decide +kernel
private theorem block_5332 : block 5332 = true := by decide +kernel
private theorem block_5333 : block 5333 = true := by decide +kernel

theorem checked_S380 (b : ℕ) (hl : 5320 ≤ b) (hh : b < 5334) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5320 ∨ b = 5321 ∨ b = 5322 ∨ b = 5323 ∨ b = 5324 ∨ b = 5325 ∨ b = 5326 ∨ b = 5327 ∨ b = 5328 ∨ b = 5329 ∨ b = 5330 ∨ b = 5331 ∨ b = 5332 ∨ b = 5333 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5320
  · exact block_5321
  · exact block_5322
  · exact block_5323
  · exact block_5324
  · exact block_5325
  · exact block_5326
  · exact block_5327
  · exact block_5328
  · exact block_5329
  · exact block_5330
  · exact block_5331
  · exact block_5332
  · exact block_5333

end BFAsymptotic.ExactNode.CachedNode22
