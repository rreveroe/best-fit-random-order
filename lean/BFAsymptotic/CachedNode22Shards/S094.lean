import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1316 : block 1316 = true := by decide +kernel
private theorem block_1317 : block 1317 = true := by decide +kernel
private theorem block_1318 : block 1318 = true := by decide +kernel
private theorem block_1319 : block 1319 = true := by decide +kernel
private theorem block_1320 : block 1320 = true := by decide +kernel
private theorem block_1321 : block 1321 = true := by decide +kernel
private theorem block_1322 : block 1322 = true := by decide +kernel
private theorem block_1323 : block 1323 = true := by decide +kernel
private theorem block_1324 : block 1324 = true := by decide +kernel
private theorem block_1325 : block 1325 = true := by decide +kernel
private theorem block_1326 : block 1326 = true := by decide +kernel
private theorem block_1327 : block 1327 = true := by decide +kernel
private theorem block_1328 : block 1328 = true := by decide +kernel
private theorem block_1329 : block 1329 = true := by decide +kernel

theorem checked_S094 (b : ℕ) (hl : 1316 ≤ b) (hh : b < 1330) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1316 ∨ b = 1317 ∨ b = 1318 ∨ b = 1319 ∨ b = 1320 ∨ b = 1321 ∨ b = 1322 ∨ b = 1323 ∨ b = 1324 ∨ b = 1325 ∨ b = 1326 ∨ b = 1327 ∨ b = 1328 ∨ b = 1329 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1316
  · exact block_1317
  · exact block_1318
  · exact block_1319
  · exact block_1320
  · exact block_1321
  · exact block_1322
  · exact block_1323
  · exact block_1324
  · exact block_1325
  · exact block_1326
  · exact block_1327
  · exact block_1328
  · exact block_1329

end BFAsymptotic.ExactNode.CachedNode22
