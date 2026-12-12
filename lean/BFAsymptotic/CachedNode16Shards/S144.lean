import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1296 : block 1296 = true := by decide +kernel
private theorem block_1297 : block 1297 = true := by decide +kernel
private theorem block_1298 : block 1298 = true := by decide +kernel
private theorem block_1299 : block 1299 = true := by decide +kernel
private theorem block_1300 : block 1300 = true := by decide +kernel
private theorem block_1301 : block 1301 = true := by decide +kernel
private theorem block_1302 : block 1302 = true := by decide +kernel
private theorem block_1303 : block 1303 = true := by decide +kernel
private theorem block_1304 : block 1304 = true := by decide +kernel

theorem checked_S144 (b : ℕ) (hl : 1296 ≤ b) (hh : b < 1305) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1296 ∨ b = 1297 ∨ b = 1298 ∨ b = 1299 ∨ b = 1300 ∨ b = 1301 ∨ b = 1302 ∨ b = 1303 ∨ b = 1304 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1296
  · exact block_1297
  · exact block_1298
  · exact block_1299
  · exact block_1300
  · exact block_1301
  · exact block_1302
  · exact block_1303
  · exact block_1304

end BFAsymptotic.ExactNode.CachedNode16
