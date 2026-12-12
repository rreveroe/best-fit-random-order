import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10332 : block 10332 = true := by decide +kernel
private theorem block_10333 : block 10333 = true := by decide +kernel
private theorem block_10334 : block 10334 = true := by decide +kernel
private theorem block_10335 : block 10335 = true := by decide +kernel
private theorem block_10336 : block 10336 = true := by decide +kernel
private theorem block_10337 : block 10337 = true := by decide +kernel
private theorem block_10338 : block 10338 = true := by decide +kernel
private theorem block_10339 : block 10339 = true := by decide +kernel
private theorem block_10340 : block 10340 = true := by decide +kernel
private theorem block_10341 : block 10341 = true := by decide +kernel
private theorem block_10342 : block 10342 = true := by decide +kernel
private theorem block_10343 : block 10343 = true := by decide +kernel
private theorem block_10344 : block 10344 = true := by decide +kernel
private theorem block_10345 : block 10345 = true := by decide +kernel

theorem checked_S738 (b : ℕ) (hl : 10332 ≤ b) (hh : b < 10346) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10332 ∨ b = 10333 ∨ b = 10334 ∨ b = 10335 ∨ b = 10336 ∨ b = 10337 ∨ b = 10338 ∨ b = 10339 ∨ b = 10340 ∨ b = 10341 ∨ b = 10342 ∨ b = 10343 ∨ b = 10344 ∨ b = 10345 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10332
  · exact block_10333
  · exact block_10334
  · exact block_10335
  · exact block_10336
  · exact block_10337
  · exact block_10338
  · exact block_10339
  · exact block_10340
  · exact block_10341
  · exact block_10342
  · exact block_10343
  · exact block_10344
  · exact block_10345

end BFAsymptotic.ExactNode.CachedNode22
