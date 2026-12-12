import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1310 : block 1310 = true := by decide +kernel
private theorem block_1311 : block 1311 = true := by decide +kernel
private theorem block_1312 : block 1312 = true := by decide +kernel
private theorem block_1313 : block 1313 = true := by decide +kernel
private theorem block_1314 : block 1314 = true := by decide +kernel
private theorem block_1315 : block 1315 = true := by decide +kernel
private theorem block_1316 : block 1316 = true := by decide +kernel
private theorem block_1317 : block 1317 = true := by decide +kernel
private theorem block_1318 : block 1318 = true := by decide +kernel
private theorem block_1319 : block 1319 = true := by decide +kernel

theorem checked_S131 (b : ℕ) (hl : 1310 ≤ b) (hh : b < 1320) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1310 ∨ b = 1311 ∨ b = 1312 ∨ b = 1313 ∨ b = 1314 ∨ b = 1315 ∨ b = 1316 ∨ b = 1317 ∨ b = 1318 ∨ b = 1319 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1310
  · exact block_1311
  · exact block_1312
  · exact block_1313
  · exact block_1314
  · exact block_1315
  · exact block_1316
  · exact block_1317
  · exact block_1318
  · exact block_1319

end BFAsymptotic.ExactNode.CachedNode12
