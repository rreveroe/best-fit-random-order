import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1330 : block 1330 = true := by decide +kernel
private theorem block_1331 : block 1331 = true := by decide +kernel
private theorem block_1332 : block 1332 = true := by decide +kernel
private theorem block_1333 : block 1333 = true := by decide +kernel
private theorem block_1334 : block 1334 = true := by decide +kernel
private theorem block_1335 : block 1335 = true := by decide +kernel
private theorem block_1336 : block 1336 = true := by decide +kernel
private theorem block_1337 : block 1337 = true := by decide +kernel
private theorem block_1338 : block 1338 = true := by decide +kernel
private theorem block_1339 : block 1339 = true := by decide +kernel
private theorem block_1340 : block 1340 = true := by decide +kernel
private theorem block_1341 : block 1341 = true := by decide +kernel
private theorem block_1342 : block 1342 = true := by decide +kernel
private theorem block_1343 : block 1343 = true := by decide +kernel

theorem checked_S095 (b : ℕ) (hl : 1330 ≤ b) (hh : b < 1344) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1330 ∨ b = 1331 ∨ b = 1332 ∨ b = 1333 ∨ b = 1334 ∨ b = 1335 ∨ b = 1336 ∨ b = 1337 ∨ b = 1338 ∨ b = 1339 ∨ b = 1340 ∨ b = 1341 ∨ b = 1342 ∨ b = 1343 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1330
  · exact block_1331
  · exact block_1332
  · exact block_1333
  · exact block_1334
  · exact block_1335
  · exact block_1336
  · exact block_1337
  · exact block_1338
  · exact block_1339
  · exact block_1340
  · exact block_1341
  · exact block_1342
  · exact block_1343

end BFAsymptotic.ExactNode.CachedNode22
