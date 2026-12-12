import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1314 : block 1314 = true := by decide +kernel
private theorem block_1315 : block 1315 = true := by decide +kernel
private theorem block_1316 : block 1316 = true := by decide +kernel
private theorem block_1317 : block 1317 = true := by decide +kernel
private theorem block_1318 : block 1318 = true := by decide +kernel
private theorem block_1319 : block 1319 = true := by decide +kernel
private theorem block_1320 : block 1320 = true := by decide +kernel
private theorem block_1321 : block 1321 = true := by decide +kernel
private theorem block_1322 : block 1322 = true := by decide +kernel

theorem checked_S146 (b : ℕ) (hl : 1314 ≤ b) (hh : b < 1323) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1314 ∨ b = 1315 ∨ b = 1316 ∨ b = 1317 ∨ b = 1318 ∨ b = 1319 ∨ b = 1320 ∨ b = 1321 ∨ b = 1322 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1314
  · exact block_1315
  · exact block_1316
  · exact block_1317
  · exact block_1318
  · exact block_1319
  · exact block_1320
  · exact block_1321
  · exact block_1322

end BFAsymptotic.ExactNode.CachedNode16
