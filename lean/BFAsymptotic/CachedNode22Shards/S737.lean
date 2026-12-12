import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10318 : block 10318 = true := by decide +kernel
private theorem block_10319 : block 10319 = true := by decide +kernel
private theorem block_10320 : block 10320 = true := by decide +kernel
private theorem block_10321 : block 10321 = true := by decide +kernel
private theorem block_10322 : block 10322 = true := by decide +kernel
private theorem block_10323 : block 10323 = true := by decide +kernel
private theorem block_10324 : block 10324 = true := by decide +kernel
private theorem block_10325 : block 10325 = true := by decide +kernel
private theorem block_10326 : block 10326 = true := by decide +kernel
private theorem block_10327 : block 10327 = true := by decide +kernel
private theorem block_10328 : block 10328 = true := by decide +kernel
private theorem block_10329 : block 10329 = true := by decide +kernel
private theorem block_10330 : block 10330 = true := by decide +kernel
private theorem block_10331 : block 10331 = true := by decide +kernel

theorem checked_S737 (b : ℕ) (hl : 10318 ≤ b) (hh : b < 10332) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10318 ∨ b = 10319 ∨ b = 10320 ∨ b = 10321 ∨ b = 10322 ∨ b = 10323 ∨ b = 10324 ∨ b = 10325 ∨ b = 10326 ∨ b = 10327 ∨ b = 10328 ∨ b = 10329 ∨ b = 10330 ∨ b = 10331 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10318
  · exact block_10319
  · exact block_10320
  · exact block_10321
  · exact block_10322
  · exact block_10323
  · exact block_10324
  · exact block_10325
  · exact block_10326
  · exact block_10327
  · exact block_10328
  · exact block_10329
  · exact block_10330
  · exact block_10331

end BFAsymptotic.ExactNode.CachedNode22
